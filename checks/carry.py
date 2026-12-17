"""Exhaustive test of the carry lemma in one coordinate.

For w' = w + a(s - r) + p a (z - w) in Z_h with h = p^(m-1), and for
z' = z + b(s - r) + p b (z - w), every digit of the output is
interpolated as a reduced polynomial over F_p in the digits of the two
suffixes and of the foreign residue, with the own residue fixed. The
test confirms the weighted degree bound p^j in layer j for

    own suffix digit in layer i      weight p^i
    foreign suffix digit in layer i  weight p^(i+1)
    foreign residue                  weight 1

for every multiplier modulo h, every own residue and every layer.

Three further facts used in the paper are checked on the same polynomials.

1. The foreign suffix digit in the top layer m - 2 does not occur in any
   output digit (Section 5), so the foreign monomials of Section 6 have
   no digit in that layer.
2. If p^e divides the multiplier, the bound p^j still holds when the
   foreign residue has weight p^e and the foreign suffix digit in layer
   i has weight p^(i+1+e) (the remark on indices that are close
   p-adically).
3. For a multiplier prime to p and every own residue, the digit in layer
   j of the first output contains the monomial s w_0^(p-1) ... w_(j-1)^(p-1)
   with coefficient (-1)^j times the multiplier, and weight exactly p^j. This
   explains why the weights p^j cannot be lowered
   (limits of the method).
"""
import sys

from lib import digits, interpolate, weight_table, weighted_degree

CASES = [(2, 2), (2, 3), (2, 4), (2, 5), (3, 2), (3, 3), (5, 2), (7, 2),
         (5, 3)]
FULL = [(3, 4), (2, 6), (11, 2)]


def check(p, m):
    h = p ** (m - 1)
    k = 2 * m - 1                      # own digits, foreign residue, foreign digits
    weights = ([p ** i for i in range(m - 1)] + [1]
               + [p ** (i + 1) for i in range(m - 1)])
    wtab = weight_table(p, weights)
    points = []
    for index in range(p ** k):
        d = digits(index, p, k)
        own = sum(d[i] * p ** i for i in range(m - 1))
        other = sum(d[m + i] * p ** i for i in range(m - 1))
        points.append((own, d[m - 1], other))
    attained = [0] * (m - 1)
    count = 0
    top = p ** (2 * m - 2)             # index stride of the top foreign digit
    for mult in range(h):
        valuation = 0
        while mult and mult % p ** (valuation + 1) == 0:
            valuation += 1
        if mult == 0:
            valuation = m - 1
        heavy = [weight_table(p, [p ** i for i in range(m - 1)] + [p ** e]
                              + [p ** (i + 1 + e) for i in range(m - 1)])
                 for e in range(1, valuation + 1)]
        for fixed in range(p):
            # first output: own = w, foreign residue = s, own residue = r
            first = [(w + mult * (s - fixed) + p * mult * (z - w)) % h
                     for w, s, z in points]
            # second output: own = z, foreign residue = r, own residue = s
            second = [(z + mult * (fixed - r) + p * mult * (z - w)) % h
                      for z, r, w in points]
            for which, out in enumerate((first, second)):
                for j in range(m - 1):
                    coef = interpolate([(v // p ** j) % p for v in out], p, k)
                    deg = weighted_degree(coef, wtab)
                    assert deg <= p ** j, (p, m, mult, fixed, j, deg)
                    attained[j] = max(attained[j], deg)
                    count += 1
                    # 1. the top foreign digit does not occur
                    assert not any(coef[top:]), (p, m, mult, fixed, j)
                    # 2. heavier foreign weights when p^e divides the multiplier
                    for table in heavy:
                        assert weighted_degree(coef, table) <= p ** j
                    # 3. the carry monomial s * prod_{i<j} w_i^(p-1)
                    carry = (p ** j - 1) + p ** (m - 1)
                    expected = ((-1) ** (j + which) * mult) % p
                    assert coef[carry] == expected, (p, m, mult, fixed, j, which)
                    assert wtab[carry] == p ** j
    assert attained == [p ** j for j in range(m - 1)]   # the bound is sharp
    return count


def worked_example():
    """The displayed example for q = 8, a = 1, r = 0."""
    p, m, k = 2, 3, 5                  # variables w0, w1, s, z0, z1
    values = []
    for index in range(2 ** k):
        w0, w1, s, z0, z1 = digits(index, 2, k)
        w, z = w0 + 2 * w1, z0 + 2 * z1
        values.append((w + s + 2 * (z - w)) % 4)
    layer0 = interpolate([v % 2 for v in values], 2, k)
    layer1 = interpolate([v // 2 for v in values], 2, k)
    name = {1: "w0", 2: "w1", 4: "s", 8: "z0", 16: "z1"}

    def terms(coef):
        return sorted("*".join(name[b] for b in name if i & b) or "1"
                      for i, c in enumerate(coef) if c)
    assert terms(layer0) == ["s", "w0"]
    assert terms(layer1) == ["w0", "w0*s", "w1", "z0"]


def main():
    worked_example()
    print("worked example modulo 8: passed")
    cases = CASES + (FULL if "--full" in sys.argv else [])
    for p, m in cases:
        n = check(p, m)
        print(f"p = {p}, m = {m}: {n} digit polynomials, all of weighted"
              f" degree at most p^j, bound attained in every layer")
    print("top foreign digit absent, heavier weights for multipliers divisible"
          " by p, signed carry coefficient for both outputs: passed")
    print("carry: passed")


if __name__ == "__main__":
    main()
