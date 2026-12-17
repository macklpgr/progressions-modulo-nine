"""Small exact helpers over F_p. Standard library only.

A function of k digit variables is stored as a list of p**k values. The
entry with index sum(x_i * p**i) is the value at (x_0, ..., x_{k-1}).
Reduced polynomials use the same indexing for exponent vectors.
"""
from math import comb


def digits(index, p, k):
    return [(index // p ** i) % p for i in range(k)]


def transform(p):
    """T[e][u] is the coefficient of x^e in the indicator of x = u."""
    table = [[0] * p for _ in range(p)]
    for u in range(p):
        for e in range(p):
            # 1 - (x - u)^(p - 1), expanded in powers of x
            c = -comb(p - 1, e) * pow(-u, p - 1 - e, p)
            table[e][u] = ((e == 0) + c) % p
    return table


def interpolate(values, p, k):
    """Coefficients of the reduced polynomial with the given values."""
    table = transform(p)
    coef = list(values)
    assert len(coef) == p ** k
    for i in range(k):
        stride = p ** i
        for base in range(len(coef)):
            if (base // stride) % p:
                continue
            column = [coef[base + u * stride] for u in range(p)]
            if any(column):
                for e in range(p):
                    coef[base + e * stride] = sum(
                        table[e][u] * column[u] for u in range(p)) % p
    return coef


def evaluate(coef, p, k):
    """Inverse of interpolate, used only to test the helpers."""
    vals = list(coef)
    for i in range(k):
        stride = p ** i
        for base in range(len(vals)):
            if (base // stride) % p:
                continue
            column = [vals[base + e * stride] for e in range(p)]
            for u in range(p):
                vals[base + u * stride] = sum(
                    column[e] * pow(u, e, p) for e in range(p)) % p
    return vals


def weight_table(p, weights):
    """Weight of every exponent vector for the given variable weights."""
    table = [0]
    for weight in weights:
        table = [x + e * weight for e in range(p) for x in table]
    return table


def weighted_degree(coef, weights_of_index):
    return max((weights_of_index[i] for i, c in enumerate(coef) if c),
               default=-1)


def echelon(rows, order, p):
    """Echelon form with columns visited in the given order.

    Returns pairs (pivot column, row). Each row is zero at all columns
    that come before its pivot in the order, and equals one at the pivot.
    """
    rows = [list(r) for r in rows]
    out = []
    for col in order:
        pick = next((i for i, r in enumerate(rows) if r[col]), None)
        if pick is None:
            continue
        row = rows.pop(pick)
        inv = pow(row[col], p - 2, p)
        row = [x * inv % p for x in row]
        for r in rows:
            if r[col]:
                c = r[col]
                for j, x in enumerate(row):
                    if x:
                        r[j] = (r[j] - c * x) % p
        out.append((col, row))
    return out


def supported_subspace(rows, inside, npoints, p):
    """Basis of the vectors in the row space that vanish off `inside`."""
    inside = set(inside)
    outside = [x for x in range(npoints) if x not in inside]
    order = outside + sorted(inside)
    return [row for col, row in echelon(rows, order, p) if col in inside]


def opposite_pivots(basis, order, p):
    """All (t, f, g) as in the pivot lemma for the span of `basis`.

    `order` lists the columns in increasing order. f is zero before t,
    g is zero after t, and f(t) = g(t) = 1.
    """
    forward = dict(echelon(basis, order, p))
    backward = dict(echelon(basis, order[::-1], p))
    return [(t, forward[t], backward[t]) for t in order
            if t in forward and t in backward]


def self_test():
    import random
    rng = random.Random(1)
    for p, k in [(2, 5), (3, 4), (5, 3), (7, 2)]:
        vals = [rng.randrange(p) for _ in range(p ** k)]
        assert evaluate(interpolate(vals, p, k), p, k) == vals


if __name__ == "__main__":
    self_test()
    print("lib: interpolation round trip passed")
