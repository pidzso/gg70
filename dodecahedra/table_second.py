# Second program for the two families of Table 1: the rows are typed in below. Exact; floating point only proposes vertices, which are
# then computed and tested exactly. Congruence is decided under all 120 isomorphisms of the face structures.
# usage: python table_second.py 16 | 20 | control      control: the first entry of row 13 of the family 16 raised by 1
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
from scipy.spatial import HalfspaceIntersection
from scipy.optimize import linprog
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
T16 = """245 245 747 90;0 443 443 271;1 449 745 0;491 491 527 112;425 425 657 0;390 460 652 65;357 596 596 1;461 539 539 91;403 543 621 0;518 518 518 84;493 493 571 77;471 471 625 49;445 510 608 56;398 590 590 0;503 539 539 56;442 540 605 0;505 505 583 35;481 559 559 21;534 534 534 28;523 523 559 0"""
T20 = """28 28 118 7;16 73 73 41;0 90 117 0;62 62 77 36;57 57 117 0;37 84 110 6;34 102 102 1;58 81 81 26;38 89 112 0;77 77 77 25;72 72 93 17;69 69 110 2;53 90 104 4;47 100 100 0;77 85 85 14;63 84 106 0;79 79 98 5;71 93 93 3;86 86 86 5;84 84 92 0"""
rows = [tuple(map(int, r.split())) for r in (T20 if "20" in sys.argv[1:] else T16).split(";")]
if "control" in sys.argv: rows[13] = (rows[13][0] + 1,) + rows[13][1:]; print("control: first entry of row 13 raised by 1")
gnum = Fr(1, 2)
F = {}
for i, r in enumerate(rows):
    for p in itertools.permutations(range(3)):
        for s in (1, -1):
            F.setdefault((r[p[0]], r[p[1]], r[p[2]], s * r[3]), i)
print("functions", len(F), "per row", [sum(1 for v in F.values() if v == i) for i in range(len(rows))])
fs = list(F)
walls = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, 1), (1, 1, 1, -1)]
def solve(a, b, c):
    M = [list(map(Fr, x)) + [Fr(0)] for x in (a, b, c)] + [[Fr(1), Fr(1), Fr(1), Fr(0), Fr(1)]]
    for i in range(4):
        k = next((k for k in range(i, 4) if M[k][i] != 0), None)
        if k is None: return None
        M[i], M[k] = M[k], M[i]
        d = M[i][i]; M[i] = [x / d for x in M[i]]
        for j in range(4):
            if j != i and M[j][i] != 0:
                q = M[j][i]; M[j] = [x - q * y for x, y in zip(M[j], M[i])]
    return tuple(M[i][4] for i in range(4))
dot = lambda h, v: sum(x * y for x, y in zip(h, v))
tiles = []
for r in rows:
    H = [tuple(x - y for x, y in zip(r, f)) for f in fs if f != r] + walls   # h >= 0 on the tile
    A = np.array([[-(h[0] - h[2]), -(h[1] - h[2]), -h[3], -h[2]] for h in H], float)
    n = np.linalg.norm(A[:, :3], axis=1)
    lp = linprog([0, 0, 0, -1], A_ub=np.c_[A[:, :3], n], b_ub=-A[:, 3], bounds=[(None, None)] * 4)
    hs = HalfspaceIntersection(A, lp.x[:3])
    V = {}
    for q in hs.intersections:
        val = A[:, :3] @ q + A[:, 3]
        t = np.argsort(-val / n)[:3]
        v = solve(*[H[k] for k in t])
        vals = [dot(h, v) for h in H]
        assert min(vals) >= 0, "not a vertex"
        V[v] = frozenset(k for k, x in enumerate(vals) if x == 0)
    assert len(V) == 20 and all(len(s) == 3 for s in V.values()), ("vertices", len(V))
    fac = {}
    for v, s in V.items():
        for k in s: fac.setdefault(k, []).append(v)
    assert len(fac) == 12 and all(len(x) == 5 for x in fac.values()), "faces"
    vs = list(V); adj = [[j for j in range(20) if j != i and len(V[vs[i]] & V[vs[j]]) == 2] for i in range(20)]
    assert all(len(a) == 3 for a in adj)      # every edge ends in the list, so no vertex is missing
    seen = {0}; st = [0]
    while st:
        for j in adj[st.pop()]:
            if j not in seen: seen.add(j); st.append(j)
    assert len(seen) == 20
    D = [[sum((x - y) ** 2 for x, y in zip(a[:3], b[:3])) + gnum * (a[3] - b[3]) ** 2 for b in vs] for a in vs]
    tiles.append((adj, D))
print("all tiles are convex polyhedra with 20 simple vertices and 12 pentagons")
def isos(a, b):
    A, B = a[0], b[0]
    for s in range(20):
        for q in itertools.permutations(B[s]):
            m = {0: s}; m.update(zip(A[0], q)); order = [0] + A[0]; ok = True; i = 1
            # extend by the face structure: a simple planar graph map is fixed by one vertex star
            ch = True
            while ch and ok:
                ch = False
                for u in list(m):
                    img = set(B[m[u]]); done = {m[w] for w in A[u] if w in m}
                    rest = [w for w in A[u] if w not in m]
                    if not done <= img: ok = False; break
                    if len(rest) == 1:
                        r = list(img - done)
                        if len(r) != 1: ok = False; break
                        m[rest[0]] = r[0]; ch = True
                if not ch and ok and len(m) < 20:
                    # two unknown neighbours of u: use the 5-circuits through known paths x-u
                    for u in list(m):
                        rest = [w for w in A[u] if w not in m]
                        for w in rest:
                            c = [y for y in B[m[u]] if y not in m.values()]
                            good = []
                            for y in c:
                                if all((dist(A, w, k) == dist(B, y, m[k])) for k in m): good.append(y)
                            if len(good) == 1: m[w] = good[0]; ch = True; break
                        if ch: break
            if ok and len(m) == 20 and len(set(m.values())) == 20 and all(m[w] in B[m[u]] for u in range(20) for w in A[u]): yield m
from functools import lru_cache
_d = {}
def dist(A, x, y):
    k = id(A)
    if k not in _d:
        R = []
        for s in range(20):
            d = {s: 0}; f = [s]
            for u in f:
                for w in A[u]:
                    if w not in d: d[w] = d[u] + 1; f.append(w)
            R.append(d)
        _d[k] = R
    return _d[k][x][y]
print("isomorphisms tile 0 to itself", sum(1 for _ in isos(tiles[0], tiles[0])))
cl = []
for i, t in enumerate(tiles):
    for c in cl:
        s = tiles[c[0]]
        if sorted(sum(t[1], [])) != sorted(sum(s[1], [])): continue
        if any(all(t[1][a][b] == s[1][m[a]][m[b]] for a in range(20) for b in range(a)) for m in isos(t, s)): c.append(i); break
    else: cl.append([i])
print("congruence classes", len(cl), [c for c in cl if len(c) > 1])
print("ACCEPTED")
