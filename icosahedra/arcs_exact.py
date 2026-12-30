# arcs_exact.py            the search for the segments shorter than 360 degrees (Lemma 3.3, Table 1), exact in Q(sqrt5)
# arcs_exact.py control    the same search with a smaller regular pentagon: (T1) must fail
#
# A corner of a pentagon is a vector over Q(sqrt5); the corners of the first pentagon are the vectors from a vertex of the regular
# icosahedron to its neighbours. The next pentagon of a strip is the mirror image of the last one in the plane of the common side.
# Every decision of the search is the sign of a number a + b sqrt5 with rational a, b. Floating point only for printing lengths and
# angles and for the test of (T1), whose margin is printed.
import functools, math, sys
from fractions import Fraction as F
from itertools import product
CONTROL = sys.argv[1:] == ['control']

class Q:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = F(a); s.b = F(b)
    def __add__(s, o): return Q(s.a+o.a, s.b+o.b)
    def __sub__(s, o): return Q(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return Q(s.a*o.a+5*s.b*o.b, s.a*o.b+s.b*o.a)
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def __str__(s): return '%s%s%s sqrt5' % (s.a, '+' if s.b > 0 else '', s.b) if s.b else str(s.a)
    def inv(s):
        n = s.a*s.a-5*s.b*s.b
        return Q(s.a/n, -s.b/n)
    def sign(s):
        a, b = s.a, s.b
        sa = (a > 0)-(a < 0); sb = (b > 0)-(b < 0)
        if sa == 0: return sb
        if sb == 0 or sa == sb: return sa
        return sa if a*a > 5*b*b else sb
    def f(s): return float(s.a)+float(s.b)*math.sqrt(5)

def dot(u, v): return u[0]*v[0]+u[1]*v[1]+u[2]*v[2]
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def det(u, v, w): return dot(cross(u, v), w)
def neg(u): return tuple(Q(0)-x for x in u)
def sub(u, v): return tuple(x-y for x, y in zip(u, v))
def scal(c, u): return tuple(c*x for x in u)

phi = Q(F(1, 2), F(1, 2)); one = Q(1); zero = Q(0)
# icosahedron with vertices (0,+-1,+-phi) and cyclic images, edge 2; the vertex P0 = (0,1,phi)
V = []
for s, t in product((1, -1), repeat=2):
    p = (zero, Q(s), Q(t)*phi)
    V += [p, (p[2], p[0], p[1]), (p[1], p[2], p[0])]
P0 = (zero, one, phi)
nb = [sub(v, P0) for v in V if dot(sub(v, P0), sub(v, P0)) == Q(4)]
assert len(nb) == 5
order = [nb[0]]                                  # cyclic order: neighbours on the pentagon have inner product 2 (60 degrees)
while len(order) < 5:
    order.append([w for w in nb if w not in order and dot(w, order[-1]) == Q(2)][0])
if det(order[0], order[1], order[2]).sign() < 0: order = [order[0]]+order[:0:-1]
if CONTROL:                                      # a tenth of the axis -P0 is added to every corner: again a regular pentagon, smaller
    order = [tuple(x-Q(F(1, 10))*y for x, y in zip(w, P0)) for w in order]
NORM, SIDE = dot(order[0], order[0]), dot(order[0], order[1])
def pentagon_ok(p):                              # five sides of the same length, convex, counterclockwise
    return all(dot(x, x) == NORM for x in p) and all(dot(p[i], p[(i+1) % 5]) == SIDE for i in range(5)) \
        and all(det(p[i], p[(i+1) % 5], p[(i+j) % 5]).sign() > 0 for i in range(5) for j in (2, 3, 4))
assert pentagon_ok(order)

def mirror(p, x, y):
    n = cross(x, y); c = dot(p, n)*dot(n, n).inv()
    return sub(p, scal(Q(2)*c, n))

A = order[0]
def proj(X, v): return sub(scal(dot(X, X), v), scal(dot(X, v), X))     # direction at X towards v, up to a positive factor
def side(u, v): return det(A, u, v).sign()                             # +1: v is on the left of the great circle from A in direction u

segs = []; nodes = 1
def add_seg(u, vid, half, pos, strip): segs.append((vid, half, dict(pos), [list(p) for p in strip], u))
def next_pentagon(pent, l, r, pos, k):
    new = {w: w if w in (l, r) else (k, w if not isinstance(w, tuple) else w[1]) for w in pent}
    pos2 = dict(pos)
    for w in pent:
        if new[w] != w: pos2[new[w]] = mirror(pos[w], pos[l], pos[r])
    pent2 = [new[w] for w in reversed(pent)]
    assert pentagon_ok([pos2[w] for w in pent2])
    return pent2, pos2

def rec(strip, L, R, uL, uR, half, pos):
    """the rays with a direction strictly between uR (right) and uL (left) enter strip[-1] through its side L-R (L is the left end)"""
    global nodes
    nodes += 1
    pent = strip[-1]; i = pent.index(L)
    assert pent[(i+1) % 5] == R
    chain = [L]+[pent[(i-j) % 5] for j in (1, 2, 3)]+[R]               # corners from left to right
    crit = []
    for w in chain[1:4]:
        t = proj(A, pos[w])
        for d in (t, neg(t)):
            if side(uR, d) > 0 and side(d, uL) > 0: crit.append((w, d))
    crit.sort(key=functools.cmp_to_key(lambda p, q: -1 if side(q[1], p[1]) > 0 else (1 if side(p[1], q[1]) > 0 else 0)))
    for p, q in zip(crit, crit[1:]): assert side(q[1], p[1]) > 0       # no ties
    for w, d in crit:
        sw = dot(d, pos[w]).sign(); assert sw != 0
        h = half+(sw != (1 if half % 2 == 0 else -1))                  # number of passages through 180 degrees
        if h < 2: add_seg(d, w, h, pos, strip)
    bounds = [uL]+[d for _, d in crit]+[uR]
    for a, b in zip(bounds, bounds[1:]):
        m = tuple(x+y for x, y in zip(a, b))                           # a direction strictly inside
        assert side(m, a) > 0 and side(b, m) > 0
        sg = [side(m, pos[w]) for w in chain]
        assert 0 not in sg and sg[0] > 0 and sg[4] < 0
        ch = [j for j in range(4) if sg[j] != sg[j+1]]
        assert len(ch) == 1
        nl, nr = chain[ch[0]], chain[ch[0]+1]                          # the side through which the rays leave
        x, y = det(A, m, pos[nl]), det(A, m, pos[nr])
        z = tuple(p*(zero-y)+q*x for p, q in zip(pos[nl], pos[nr]))    # crossing point
        assert det(A, m, z).sign() == 0
        sz = dot(m, z).sign(); assert sz != 0
        assert det(pos[nl], pos[nr], A).sign() != 0                    # so sz is the same for all directions between a and b
        h = half+(sz != (1 if half % 2 == 0 else -1))
        if h >= 2: continue                                            # the rays have reached length 360
        pent2, pos2 = next_pentagon(pent, nl, nr, pos, len(strip))
        rec(strip+[pent2], nl, nr, a, b, h, pos2)

pos = {j: order[j] for j in range(5)}; first = [0, 1, 2, 3, 4]
add_seg(proj(A, pos[1]), 1, 0, pos, [first])                           # the edge
crit = [(3, proj(A, pos[3])), (2, proj(A, pos[2]))]                    # the diagonals
for w, d in crit: add_seg(d, w, 0, pos, [first])
b = [proj(A, pos[4]), crit[0][1], crit[1][1], proj(A, pos[1])]
for (l, r), a, c in zip([(4, 3), (3, 2), (2, 1)], b, b[1:]):
    assert side(c, a) > 0
    pent2, pos2 = next_pentagon(first, l, r, pos, 1)
    rec([first, pent2], l, r, a, c, 0, pos2)
print('nodes of the search', nodes)

def analyse(sg):
    """length, exact cosine, crossed pentagons, and the shortest edge paths in the strip with the properties (T1) to (T4)"""
    vid, half, pos, strip, u = sg
    X = pos[vid]; co = dot(A, X)*NORM.inv()
    ang = math.degrees(math.acos(max(-1, min(1, co.f()))))
    if dot(u, X).sign() < 0: ang = 360-ang
    edges = {}
    for j, p in enumerate(strip):
        for t in range(5): edges.setdefault(frozenset((p[t], p[(t+1) % 5])), set()).add(j+1)
    adj = {}
    for e in edges:
        x, y = tuple(e); adj.setdefault(x, []).append(y); adj.setdefault(y, []).append(x)
    fr = [[0]]
    while not any(p[-1] == vid for p in fr): fr = [p+[y] for p in fr for y in adj[p[-1]] if y not in p]
    out = []
    n = cross(A, u); back = cross(X, n)                                # tangent at the end, pointing back along the segment
    assert dot(cross(n, A), u).sign() > 0
    def an(t, w): return math.degrees(math.acos(max(-1, min(1, dot(t, w).f()/math.sqrt(dot(t, t).f()*dot(w, w).f())))))
    for p in [p for p in fr if p[-1] == vid]:
        k = len(p)-1; two = set(); apart = True
        for i in range(1, k):
            e, g = edges[frozenset((p[i-1], p[i]))], edges[frozenset((p[i], p[i+1]))]
            two |= e & g
            if not e & g and min(abs(x-y) for x in e for y in g) != 1: apart = False
        e1, e2 = proj(A, pos[p[1]]), proj(X, pos[p[-2]])
        T1 = ang-54*k > -1e-9
        T2 = k == 1 or (len(two) >= 1 and (k < 3 or len(two) >= 2))
        T3 = dot(u, e1).sign() > 0 and dot(back, e2).sign() > 0        # exact
        out.append((k, sorted(two), an(u, e1), an(back, e2), T1, T2, T3, apart))
    crossed = 0 if len(strip) == 1 and out[0][0] == 1 else len(strip)
    return ang, co, crossed, out
rows = {}
for s in segs:
    ang, co, crossed, out = analyse(s)
    good = [o for o in out if all(o[4:])]
    rows.setdefault((round(ang, 4), str(co), crossed, (good or out)[0][0]), []).append(((good or out)[0], ang, bool(good)))
ok = True; margin = []; angles = []
for (ang, co, crossed, k), r in sorted(rows.items()):
    o = r[0][0]; ok = ok and all(x[2] for x in r)
    print('length %.4f (cosine %s) k %d crossed pentagons %d, with two consecutive edges of w: %s, end angles %.2f %.2f, mirror images %d, (T1) to (T4) %s'
          % (ang, co, k, crossed, o[1], o[2], o[3], len(r), all(x[2] for x in r)))
    margin.append((r[0][1]-54*k, k)); angles.append(90-max(o[2], o[3]))
print('different segments', len(rows))
print('length minus 54k: diagonal %.6f, least of the others %.4f; 90 minus the largest end angle %.4f'
      % ([m for m, k in margin if k == 2][0], min(m for m, k in margin if k != 2), min(angles)))
print('(T1) to (T4) hold for every segment:', ok)
