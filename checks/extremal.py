"""Small sets without four consecutive terms with a step of full order.

The pattern is x, x + d, x + 2d, x + 3d in Z_q^n with q a power of two
and d odd in some coordinate. For q = 4 a copy is a coset of a cyclic
subgroup of order four.

Checked here, exactly and with the standard library only
  1. In Z_4^2 the largest set without a copy has 10 points (all 65536
     subsets are examined). The set drawn in Figure 1 is one of them.
  2. In Z_8 and Z_16 the largest sets have 6 and 12 points.
  3. The preimage in Z_8^2 of the set of Figure 1 has 40 points and no
     copy with a step of order eight. It contains progressions of four
     distinct terms whose step has order four.
  4. A set of 36 points in Z_4^3 without a copy, the size that Elsholtz
     and Pach (Des. Codes Cryptogr. 88 (2020), Theorem 3.5) prove to be
     the maximum.
  5. The set of 128 points in Z_4^4 without a copy from the proof of
     their Theorem 3.5. With preimages and Cartesian powers it gives sets
     of density 2^(-n/4) without a copy in Z_q^n for every power of two
     q >= 4 and every n divisible by four.

Items 4 and 5 check the sets only. That 36 and 128 are maxima is their
theorem and is not re-proved here.
"""
from fractions import Fraction
from itertools import product


def copies(q, n):
    """All copies as sets of indices into the list of points."""
    points = list(product(range(q), repeat=n))
    index = {x: i for i, x in enumerate(points)}
    found = set()
    for x in points:
        for d in points:
            if all(c % 2 == 0 for c in d):
                continue
            found.add(frozenset(
                index[tuple((x[k] + i * d[k]) % q for k in range(n))]
                for i in range(4)))
    return points, index, found


def free(members, found):
    return not any(c <= members for c in found)


def largest(q, n):
    """Exhaustive maximum over all subsets, by bit masks."""
    points, index, found = copies(q, n)
    masks = [sum(1 << i for i in c) for c in found]
    best, count = 0, 0
    for subset in range(1 << len(points)):
        size = bin(subset).count("1")
        if size < best:
            continue
        if all(subset & m != m for m in masks):
            if size > best:
                best, count = size, 0
            count += 1
    return best, count


FIGURE = {(x, y) for x in range(4) for y in range(4)} - (
    {(x, 1) for x in range(3)} | {(0, y) for y in range(3)} | {(3, 3)})

CUBE = [
    (0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 2), (0, 1, 3),
    (0, 2, 0), (0, 2, 2), (0, 2, 3), (0, 3, 3), (1, 0, 0), (1, 1, 0),
    (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 0),
    (1, 3, 2), (1, 3, 3), (2, 0, 3), (2, 1, 3), (2, 2, 1), (2, 3, 0),
    (2, 3, 2), (2, 3, 3), (3, 0, 0), (3, 1, 0), (3, 1, 1), (3, 1, 2),
    (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 0), (3, 3, 1), (3, 3, 2)]


def elsholtz_pach_128():
    """Residue r in F_2^4, top digits y in the hyperplane orthogonal to
    phi(r') + e_4, where r' is r without its last coordinate."""
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)

    def plus(*vs):
        return tuple(sum(c) % 2 for c in zip(*vs))
    phi = {(0, 0, 0): (0, 0, 0), e1: e1, e2: plus(e1, e2),
           e3: plus(e1, e2, e3), plus(e1, e2): plus(e2, e3),
           plus(e1, e3): e3, plus(e2, e3): plus(e1, e3),
           plus(e1, e2, e3): e2}
    assert sorted(phi.values()) == sorted(phi)
    points = []
    for r in product(range(2), repeat=4):
        normal = phi[r[:3]] + (1,)
        for y in product(range(2), repeat=4):
            if sum(a * b for a, b in zip(y, normal)) % 2 == 0:
                points.append(tuple(a + 2 * b for a, b in zip(r, y)))
    return points


def main():
    best, count = largest(4, 2)
    assert (best, count) == (10, 64)
    points, index, found = copies(4, 2)
    assert len(found) == 24 and len(FIGURE) == 10
    assert free(frozenset(index[x] for x in FIGURE), found)
    print("Z_4^2: 24 copies, largest set without a copy has 10 points,"
          " 64 such sets, the set of Figure 1 is one of them")

    assert largest(8, 1)[0] == 6 and largest(16, 1)[0] == 12
    print("Z_8 and Z_16: largest sets without a copy have 6 and 12 points")

    points, index, found = copies(8, 2)
    lift = {x for x in points if (x[0] % 4, x[1] % 4) in FIGURE}
    assert len(lift) == 40
    assert free(frozenset(index[x] for x in lift), found)
    order_four = [(x, d) for x in points for d in product((0, 2, 4, 6), repeat=2)
                  if any(c % 4 for c in d)
                  and all(tuple((x[k] + i * d[k]) % 8 for k in range(2)) in lift
                          for i in range(4))]
    assert order_four
    print("Z_8^2: the preimage of Figure 1 has 40 points and no copy with a"
          f" step of order eight, but {len(order_four)} progressions (x, d)"
          " of four distinct terms with a step of order four")

    points, index, found = copies(4, 3)
    assert len(found) == 448 and len(set(CUBE)) == 36
    assert free(frozenset(index[x] for x in CUBE), found)
    print("Z_4^3: a set of 36 of 64 points without a copy")

    big = elsholtz_pach_128()
    assert len(set(big)) == 128
    members = set(big)
    hits = 0
    for x in product(range(4), repeat=4):
        for d in product(range(4), repeat=4):
            if all(c % 2 == 0 for c in d):
                continue
            hits += all(tuple((x[k] + i * d[k]) % 4 for k in range(4))
                        in members for i in range(4))
    assert hits == 0
    print("Z_4^4: the 128 points of Elsholtz and Pach contain no copy,"
          " density 1/2 = 2^(-4/4)")
    # (log 2)/4 < 0.174, as 2 is below a partial sum of exp(0.696)
    x = Fraction(696, 1000)
    assert 2 < 1 + x + x ** 2 / 2 + x ** 3 / 6 + x ** 4 / 24 + x ** 5 / 120
    print("(log 2)/4 < 0.174: passed")
    print("extremal: passed")


if __name__ == "__main__":
    main()
