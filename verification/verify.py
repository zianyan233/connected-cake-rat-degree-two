"""Finite exact checks, not a decision procedure for safety."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache

H, D = Q(1, 2), Q(1, 3)


class Law:
    """Linear CDF specified by successive right endpoints and densities."""
    def __init__(self, cells):
        left, mass, table = Q(0), Q(0), []
        for right, height in cells:
            assert left < right and height >= 0
            height = Q(height)
            if table and table[-1][2] == height:
                start, _, _, initial = table.pop()
            else:
                start, initial = left, mass
            table.append((start, right, height, initial))
            mass += (right-left)*height
            left = right
        assert left == 1 and mass > 0
        self.table, self.mass = table, mass
        self.signs = tuple(int(b[2] > a[2]) for a, b in zip(table, table[1:]))

    @lru_cache(None)
    def __call__(self, x):
        for a, b, h, s in self.table:
            if x <= b:
                return (s + (x-a)*h)/self.mass
        raise ValueError

    @lru_cache(None)
    def mark(self, p, last=False):
        t = p*self.mass
        for a, b, h, s in (reversed(self.table) if last else self.table):
            if s <= t <= s+(b-a)*h:
                if h:
                    return a+(t-s)/h
                return b if last else a
        raise ValueError


def grid(*w):
    return Law((Q(i+1, len(w)), x) for i, x in enumerate(w))


def band(k):
    return k.mark(D), k.mark(2*D, True)


@lru_cache(None)
def wraps(t, k):
    a, b = band(k)
    return t(a) == t(b) == H


def piece(v, ab):
    a, b = ab
    return v(b)-v(a)


def pack(order, cuts):
    assert sorted(order) == list(range(len(order))) and len(cuts) == len(order)-1
    out = [None]*len(order)
    for i, a, b in zip(order, (Q(0), *cuts), (*cuts, Q(1))):
        assert a < b
        out[i] = (a, b)
    return tuple(out)


def protected(v, p):
    return len(v) == 3 and any(wraps(p, x) for x in v)


def valid(v, alloc):
    return all(piece(p, ab) >= (H if protected(v, p) else Q(1, len(v)))
               for p, ab in zip(v, alloc))


def fallback(v):
    # Three-agent fallback, including the ordinary race.
    src = [i for i in range(3) if protected(v, v[i])]
    if len(src) == 2:
        i, j = src
        k = 3-i-j
        assert wraps(v[i], v[k]) and wraps(v[j], v[k])
        return 2, pack([i, k, j], band(v[k]))
    if src:
        i, = src
        k = next(h for h in range(3) if wraps(v[i], v[h]))
        j = 3-i-k
        a, b = band(v[k])
        if v[j](a) >= D:
            return 1, pack([j, k, i], (a, b))
        order, cuts, rest = [i], [a], [k, j]
    else:
        order, cuts, rest = [], [], [0, 1, 2]
    while len(rest) > 1:
        x = cuts[-1] if cuts else Q(0)
        y, w = min((v[h].mark(v[h](x)+D), h) for h in rest)
        cuts.append(y)
        order.append(w)
        rest.remove(w)
    return len(src), pack(order+rest, cuts)


def split(a, b, m):
    return [a+(b-a)*Q(j, m) for j in range(1, m)]


def honest(t, k, n):
    # Trim only the focal agent's end, leaving a block for the others.
    if n == 3 and wraps(t, k):
        return None
    if n == 3 and wraps(k, t):
        cut, left = band(t)[0], False
    else:
        a, b = k.mark(Q(1, n)), k.mark(Q(n-1, n), True)
        left = t(b) >= 1-t(a)
        cut = b if left else a
    rest = list(range(2, n))
    e = Q(1, 2)
    while True:
        if left and e < cut and t(cut)-t(e) > (H if n == 3 else D):
            return pack(rest+[0, 1], split(Q(0), e, n-2)+[e, cut])
        if not left and cut < 1-e and t(1-e)-t(cut) > (H if n == 3 else D):
            return pack([1, 0]+rest, [cut, 1-e]+split(1-e, Q(1), n-2))
        e /= 2


def alternatives(f, k, n):
    if n == 3 and wraps(f, k):
        return [pack(o, band(k)) for o in ([0, 1, 2], [2, 1, 0])]
    if n == 3 and wraps(k, f):
        return [pack(o, band(f)) for o in ([0, 2, 1], [1, 2, 0])]
    q, rest = Q(1, n), list(range(2, n))
    marks = [Q(0)]+[f.mark(j*q) for j in range(1, n)]+[Q(1)]
    out = []
    for a, b in zip(marks, marks[1:]):
        if k(a) > q:
            if b < 1:
                out.append(pack([1, 0]+rest, [a, b]+split(b, Q(1), n-2)))
            else:
                e = k.mark((k(a)-q)/2)
                out.append(pack(rest+[1, 0], split(Q(0), e, n-2)+[e, a]))
        elif 1-k(b) > q:
            if a > 0:
                out.append(pack(rest+[0, 1], split(Q(0), a, n-2)+[a, b]))
            else:
                e = k.mark((1+k(b)+q)/2)
                out.append(pack([0, 1]+rest, [b, e]+split(e, Q(1), n-2)))
    assert len(out) >= n-1
    return out


def small_grid():
    laws = [grid(*w) for w in product(range(3), repeat=3) if any(w)]
    laws += [grid(1, 0, 0, 1), grid(1, 0, 0, 0, 0, 1),
             grid(0, 1, 0, 0, 1, 0), grid(0, 0, 1, 1, 0, 0)]
    counts = [0]*3
    for v in product(laws, repeat=3):
        s, p = fallback(v)
        counts[s] += 1
        assert valid(v, p)
        for i, x in enumerate(v):
            if protected(v, x):
                assert piece(x, p[i]) == H
    assert all(counts)
    print('Three-agent fallback profiles by number protected:', counts)
    for n in (3, 4, 5, 6):
        caps = tests = 0
        for k, f in product(laws, repeat=2):
            out = alternatives(f, k, n)
            for p in out:
                for i, x in enumerate((f, k)):
                    assert piece(x, p[i]) >= (H if n == 3 and wraps(x, (f, k)[1-i])
                                              else Q(1, n))
            assert all(x[0][1] <= y[0][0] for x, y in combinations(out, 2))
            for t in laws:
                p = honest(t, k, n)
                if p is None:
                    caps += 1
                    assert all(piece(t, r[0]) <= H for r in out)
                else:
                    tests += 1
                    assert piece(k, p[1]) >= (H if n == 3 and wraps(k, t) else Q(1, n))
                    assert min(piece(t, r[0]) for r in out) <= (H if n == 3 else D)
                    assert piece(t, p[0]) > (H if n == 3 else D)
        print('n =', n, 'pair-plan triples:', tests, 'cap triples:', caps)


def carrier(ab, cd, bits):
    # Mixture of uniform and two localized laws. Perturb the first cell
    # by less than 1/100 in density and let Law renormalize.
    parts = [((2*a+b)/3, (a+2*b)/3) for a, b in (ab, cd)]
    knots = sorted({Q(0), Q(1), *(t for p in parts for t in p)})
    cells = []
    for a, b in zip(knots, knots[1:]):
        h = Q(1, 5)+sum(Q(2, 5)/(r-l) for l, r in parts if l <= a and b <= r)
        if a == 0 and bits:
            m = len(bits)+1
            for i in range(m):
                cells.append((b*Q(i+1, m), h))
                if i < len(bits):
                    h += Q(2*bits[i]-1, 100*m)
        else:
            cells.append((b, h))
    u = Law(cells)
    assert u.signs[:len(bits)] == tuple(bits)
    assert min(piece(u, ab), piece(u, cd)) > D
    return u


def encode_plan(p):
    order = sorted(range(len(p)), key=lambda i: p[i])
    data = order[:]
    for i in order[:-1]:
        x = p[i][1]
        data.extend([0, x.numerator, x.denominator])
    return data


def decode_valid(v):
    # Only used on valid codewords. Samples use rational cuts (tag 0).
    n = len(v)
    s = max(v, key=lambda x: len(x.signs)).signs
    it = iter(s)

    def read():
        j = 0
        while next(it):
            j += 1
        return j

    def plan():
        o = [read() for _ in v]
        cuts = []
        for _ in range(n-1):
            tag, a, b = read(), read(), read()
            cuts.append(Q(a, b) if tag == 0 else v[a].mark(Q(b, n), tag == 2))
        return pack(o, cuts)

    i = read()
    x, h = Q(read(), read()), Q(read(), read())
    p, r = plan(), plan()
    chosen = p if v[i](x) > h else r
    assert valid(v, chosen)
    return chosen


def witness(t, f, k, n):
    p = honest(t, k, n)
    r = min(alternatives(f, k, n), key=lambda z: piece(t, z[0]))
    x = next(Q(j, 60) for j in range(1, 60) if t(Q(j, 60)) != f(Q(j, 60)))
    h = (t(x)+f(x))/2
    u, w = (p, r) if t(x) > h else (r, p)
    data = [0, x.numerator, x.denominator, h.numerator, h.denominator]
    data += encode_plan(u)+encode_plan(w)
    bits = [b for j in data for b in [1]*j+[0]]
    others = [carrier(p[j], r[j], bits if j == 2 else []) for j in range(2, n)]
    assert all(len(others[0].signs) > len(z.signs) for z in [t, f, k]+others[1:])
    assert decode_valid([t, k]+others) == p
    assert decode_valid([f, k]+others) == r
    assert piece(t, p[0]) > piece(t, r[0])
    print('Shared completion n =', n, 'truth', piece(t, p[0]), 'lie', piece(t, r[0]))


if __name__ == '__main__':
    small_grid()
    flat, outer, inner = grid(1), grid(1, 0, 1), grid(0, 1, 0)
    witness(flat, outer, inner, 3)
    witness(flat, inner, outer, 3)
    witness(inner, grid(1, 2, 1), outer, 3)
    witness(flat, grid(1, 2, 0), flat, 3)
    witness(outer, flat, inner, 4)
    witness(grid(0, 0, 1), inner, flat, 5)

    first = pack([0, 1, 2], [H, Q(5, 6)])
    second = pack([0, 1, 2], [D, 2*D])
    data = [0, 1, 2, 1, 2]+encode_plan(first)+encode_plan(second)
    code = [b for j in data for b in [1]*j+[0]]
    fixed = carrier(first[2], second[2], code)
    assert decode_valid([flat, flat, fixed]) == second
    for m in (2, 10, 1000):
        assert decode_valid([grid(m+1, m-1), flat, fixed]) == first
    assert piece(flat, first[0]) == H > D == piece(flat, second[0])
    print('Full information n = 3: true value 1/3 -> 1/2')
