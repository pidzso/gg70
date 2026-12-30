# Congruence classes of the 116 tiles of Schulte's dissection of a tetrahedron (120-cell projected from a vertex x), Proposition 3.1.
# Exact in Q(sqrt5), comparison under all 120 isomorphisms. Tetrahedra: the chamber of the cubical tessellation, the chamber of type A3,
# the regular tetrahedron, and as a control a tetrahedron without symmetries.
import itertools, sys, time
from fractions import Fraction as F
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
T0 = time.time()
class Q:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = F(a); s.b = F(b)
    def __add__(s, o): return Q(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Q(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return Q(s.a * o.a + 5 * s.b * o.b, s.a * o.b + s.b * o.a)
    def inv(s): n = s.a * s.a - 5 * s.b * s.b; return Q(s.a / n, -s.b / n)
    def pos(s):
        x, y = s.a, s.b
        if x >= 0 and y >= 0: return x > 0 or y > 0
        if x <= 0 and y <= 0: return False
        return (x * x > 5 * y * y) if x > 0 else (5 * y * y > x * x)
    def t(s): return (s.a, s.b)
O = Q(0); h = Q(F(1, 2)); one = Q(1); ph = Q(F(1, 4), F(1, 4)); pi = Q(F(-1, 4), F(1, 4))
P = []
for i in range(4):
    for s in (1, -1): v = [O] * 4; v[i] = Q(s); P.append(tuple(v))
for s in itertools.product((1, -1), repeat=4): P.append(tuple(h * Q(x) for x in s))
for p in itertools.permutations(range(4)):
    if sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0:
        for s in itertools.product((1, -1), repeat=3):
            b = [x * Q(y) for x, y in zip((ph, h, pi), s)] + [O]; P.append(tuple(b[p[i]] for i in range(4)))
def ip(u, v):
    r = O
    for x, y in zip(u, v): r = r + x * y
    return r
A = [{j for j in range(120) if ip(P[i], P[j]).t() == ph.t()} for i in range(120)]
assert len({tuple(x.t() for x in p) for p in P}) == 120 and all(len(a) == 12 for a in A)
tets = {frozenset((i, j, k, l)) for i in range(120) for j in A[i] for k in A[i] & A[j] for l in A[i] & A[j] & A[k]}
assert len(tets) == 600
def vert(t):
    r = (O,) * 4
    for i in t: r = tuple(a + b for a, b in zip(r, P[i]))
    return r
VX = {t: vert(t) for t in tets}
t0 = min(tets, key=sorted); x0 = sorted(t0); X = VX[t0]
H = ip(P[x0[0]], X); assert all(ip(P[i], X).t() == H.t() for i in x0)
# support: all vertices lie on the same height over their cells and below it elsewhere
for t, v in VX.items():
    for i in range(120):
        d = H - ip(P[i], v)
        assert (d.t() == (0, 0)) if i in t else d.pos()
bar = {}
for t, v in VX.items():
    if t == t0: continue
    w = [H - ip(P[i], v) for i in x0]; s = w[0] + w[1] + w[2] + w[3]; assert s.pos()
    n = s.inv(); bar[t] = [x * n for x in w]
def flags(c):
    vs = [t for t in tets if c in t]; by = {}
    for q in vs:
        for z in q - {c}: by.setdefault(q - {z}, []).append(q)
    out = []
    for q in vs:
        for x, y, z in itertools.permutations(q - {c}):
            st = (q, x, y, z); seen = {st}; order = [st]; sv = []
            for q1, x1, y1, z1 in order:
                if q1 not in sv: sv.append(q1)
                e = q1 - {z1}; q2 = [r for r in by[e] if r != q1][0]
                for n in ((q2, x1, y1, next(iter(q2 - e))), (q1, y1, x1, z1), (q1, x1, z1, y1)):
                    if n not in seen: seen.add(n); order.append(n)
            assert len(order) == 120 and len(sv) == 20
            out.append(sv)
    return out
cells = [c for c in range(120) if c not in t0]; FL = {c: flags(c) for c in cells}
def classes(name, d2):
    pr = list(itertools.combinations(range(4), 2)); D = {}
    def dist(p, q):
        e = [a - b for a, b in zip(p, q)]; r = O
        for i, j in pr: r = r - e[i] * e[j] * Q(d2[(i, j)])
        return r.t()
    M = {}
    for c in cells:
        vs = FL[c][0]; M[c] = {frozenset((a, b)): dist(bar[a], bar[b]) for a, b in itertools.combinations(vs, 2)}
    key = {c: tuple(sorted(M[c].values())) for c in cells}; cl = {}
    n = 0; same = 0
    for c in cells:
        for r in cl.setdefault(key[c], []):
            f0 = FL[r][0]
            if any(all(M[c][frozenset((f[a], f[b]))] == M[r][frozenset((f0[a], f0[b]))] for a in range(20) for b in range(a)) for f in FL[c]): break
        else: cl[key[c]].append(c); n += 1
    print(name, ': congruence classes', n, ', different sorted distance lists', len(cl), 'secs', round(time.time() - T0), flush=True)
def d2(pts): return {(i, j): sum((a - b) ** 2 for a, b in zip(pts[i], pts[j])) for i, j in itertools.combinations(range(4), 2)}
classes('cubical chamber', d2([(0, 0, 0), (1, 0, 0), (1, 1, 0), (1, 1, 1)]))
classes('chamber of type A3', d2([(0, 0, 0), (2, 0, 0), (1, 1, 1), (1, 1, -1)]))
classes('regular tetrahedron', d2([(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]))
classes('control without symmetries (expected 116)', d2([(0, 0, 0), (7, 0, 0), (1, 5, 0), (2, 1, 6)]))
