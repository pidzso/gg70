# The two families of Table 1 from the 20 printed rows, which are read from gg70-dodecahedra.tex. Exact: every tile is found by a walk
# along its edges in rational arithmetic; floating point only proposes an interior point, which is then tested exactly.
# usage: python table_first.py          the full check
#        python table_first.py control  the first entry of row 13 raised by 1: must be rejected
#        python table_first.py write    writes the vertices of the 20 tiles of each family to data/vertices16.json, data/vertices20.json
import re, itertools, json, os, sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from scipy.optimize import linprog
import networkx as nx
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
W = os.path.dirname(os.path.abspath(__file__))
TEX = open(os.path.join(W, 'gg70-dodecahedra.tex'), encoding='utf-8').read()
tab = TEX[TEX.index(r'16 shapes\hspace'):TEX.index(r'\caption{Two members')]
rows = []
for ln in tab.splitlines():
    ln = re.sub(r'\\rule(\[[^]]*\])?\{[^}]*\}\{[^}]*\}', '', ln)
    c = re.findall(r'-?\d+', ln)
    if ln.count('&') == 9 and len(c) == 10: rows.append(list(map(int, c)))
assert [r[0] for r in rows] == list(range(20))
FAM = {'16': [tuple(r[2:6]) for r in rows], '20': [tuple(r[6:10]) for r in rows]}; COUNT = [r[1] for r in rows]
WALL = {'l1': (1, 0, 0, 0), 'l2': (0, 1, 0, 0), 'l3': (0, 0, 1, 0), 'z+': (1, 1, 1, -1), 'z-': (1, 1, 1, 1)}
dot = lambda a, b: sum(x * y for x, y in zip(a, b))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def kern(A, B):   # direction v with A.v = B.v = 0, sum of l-parts 0; coordinates (v1,v2,v3,v4), v3 = -v1-v2
    a = (A[0]-A[2], A[1]-A[2], A[3]); b = (B[0]-B[2], B[1]-B[2], B[3])
    x = (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]); return (x[0], x[1], -x[0]-x[1], x[2])
def tile(H):
    """exact: H dict name -> linear form >= 0; returns vertices -> set of tight names"""
    K = list(H); A = np.array([[H[k][0]-H[k][2], H[k][1]-H[k][2], H[k][3]] for k in K], float); b = np.array([H[k][2] for k in K], float)
    n = np.linalg.norm(A, axis=1); lp = linprog([0, 0, 0, -1], A_ub=np.c_[-A, n], b_ub=b, bounds=[(None, None)]*4)
    x, y, z = [Fr(float(t)).limit_denominator(10**7) for t in lp.x[:3]]; p = (x, y, 1-x-y, z); assert all(dot(H[k], p) > 0 for k in K)
    def shoot(p, d, skip):
        best = None; names = []
        for k in K:
            if k in skip: continue
            s = dot(H[k], d)
            if s < 0:
                t = dot(H[k], p) / Fr(-s)
                if best is None or t < best: best, names = t, [k]
                elif t == best: names.append(k)
        assert best is not None; return tuple(a + best*c for a, c in zip(p, d)), names
    p, t1 = shoot(p, (1, 2, -3, 1), ()); assert len(t1) == 1
    d = kern(H[t1[0]], (1, 5, 0, 7)); p, t2 = shoot(p, d, t1); assert len(t2) == 1
    d = kern(H[t1[0]], H[t2[0]]); p, t3 = shoot(p, d, t1 + t2)
    V = {}; st = [p]
    while st:
        p = st.pop()
        if p in V: continue
        vals = {k: dot(H[k], p) for k in K}; assert min(vals.values()) >= 0
        T = frozenset(k for k in K if vals[k] == 0); V[p] = T
        assert len(T) == 3, ('tight', len(T))
        for c in T:
            a, b = sorted(T - {c}, key=str); d = kern(H[a], H[b])
            if dot(H[c], d) < 0: d = tuple(-x for x in d)
            assert dot(H[c], d) > 0
            st.append(shoot(p, d, (a, b))[0])
    return V
def build(R):
    F = {}
    for i, r in enumerate(R):
        for p in itertools.permutations(range(3)):
            for s in (1, -1): F.setdefault((r[p[0]], r[p[1]], r[p[2]], s*r[3]), i)
    assert len(F) == 115; reps = []; allv = {}
    for r in R:
        H = {f: sub(r, f) for f in F if f != r}; H.update(WALL); V = tile(H); reps.append(V)
        assert len(V) == 20, ('vertices', len(V))
        fc = Counter(k for t in V.values() for k in t); assert len(fc) == 12 and set(fc.values()) == {5}
    wp = lambda k, p, s: ('l%d' % (p.index(int(k[1])-1)+1)) if k[0] == 'l' else (k if s == 1 else {'z+': 'z-', 'z-': 'z+'}[k])
    act = lambda f, p, s: (f[p[0]], f[p[1]], f[p[2]], s*f[3])
    for i, V in enumerate(reps):
        for p in itertools.permutations(range(3)):
            for s in (1, -1):
                for v, T in V.items():
                    D = frozenset([act(R[i], p, s)] + [wp(k, p, s) if isinstance(k, str) else act(k, p, s) for k in T])
                    assert allv.setdefault(D, act(v, p, s)) == act(v, p, s)
    assert len(allv) == 598 and all(len(D) == 4 for D in allv); return F, reps, allv
def dist(V, g): return sorted(sum(x*x for x in sub(a, b)[:3]) + g*(a[3]-b[3])**2 for a, b in itertools.combinations(V, 2))
# 600-cell, exact in Z[phi]/2: numbers (a, b) = a + b phi, phi^2 = phi + 1
mul = lambda x, y: (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def cell600():
    P = [tuple((2*s, 0) if i == j else (0, 0) for j in range(4)) for i in range(4) for s in (1, -1)]
    P += [tuple((x, 0) for x in s) for s in itertools.product((1, -1), repeat=4)]
    for p in itertools.permutations(range(4)):
        if sum(p[i] > p[j] for i in range(4) for j in range(i+1, 4)) % 2 == 0:
            for s in itertools.product((1, -1), repeat=3):
                b = [(0, s[0]), (s[1], 0), (-s[2], s[2]), (0, 0)]; P.append(tuple(b[p[i]] for i in range(4)))
    ip = lambda u, v: tuple(map(sum, zip(*[mul(x, y) for x, y in zip(u, v)])))
    assert len(set(P)) == 120 and all(ip(u, u) == (4, 0) for u in P); return P, ip   # phi/2 becomes (0, 2)
def vfile(name): return os.path.join(W, 'data', 'vertices%s.json' % name)
if __name__ == '__main__' and 'control' in sys.argv:
    R = list(FAM['16']); R[13] = (R[13][0]+1,) + R[13][1:]; print('control: first entry of row 13 raised by 1'); build(R); print('ACCEPTED')
elif __name__ == '__main__' and 'write' in sys.argv:
    for name, R in FAM.items():
        V = [sorted(v) for v in build(R)[1]]; json.dump({'g': '1/2', 'tiles': [[[str(x) for x in p] for p in t] for t in V]}, open(vfile(name), 'w', newline='\n'), separators=(',', ':'))
        print('written: data/vertices%s.json' % name)
elif __name__ == '__main__':
    P, ip = cell600(); G = nx.Graph((i, j) for i in range(120) for j in range(i) if ip(P[i], P[j]) == (0, 2)); assert G.number_of_edges() == 720
    out = {}
    for name, R in FAM.items():
        F, reps, allv = build(R); print('family with', name, 'shapes: every tile has 20 vertices, 3 facets at each, 12 pentagons; tiles per row as printed', [sum(1 for x in F.values() if x == i) for i in range(20)] == COUNT)
        ends = [frozenset(('l1', 'l2', 'l3', z)) for z in ('z+', 'z-')]; H = nx.Graph()
        for D in list(allv) + ends: H.add_edges_from(itertools.combinations(D, 2))
        cl = {frozenset(c) for c in nx.find_cliques(H)}
        print('  graph of the tiles and walls: vertices, edges', H.number_of_nodes(), H.number_of_edges(), '4-cliques are the 598 vertices and the two ends of e', cl == set(allv) | set(ends), 'isomorphic to Gamma', nx.is_isomorphic(G, H))
        o = lambda ws: {0: 1, 1: 2, 2: 6}[sum(w[0] == 'l' for w in ws)] * (2 if any(w[0] == 'z' for w in ws) else 1)
        nv = sum(Fr(1, o([k for k in D if isinstance(k, str)])) for D in allv); E = {frozenset(c) for D in allv for c in itertools.combinations(D, 3)}
        ed = Counter()
        for D in E:
            ws = [k for k in D if isinstance(k, str)]
            if len(ws) < 3: ed[(3-len(ws))*o(ws)] += Fr(1, o(ws))
        print('  per prism: vertices', nv, 'edges by number of tiles', {k: str(v) for k, v in sorted(ed.items())}, 'together', sum(ed.values()))
        hv = []
        for V in reps:
            es = [a & b for a, b in itertools.combinations(V.values(), 2) if len(a & b) == 2]; assert len(es) == 30
            hv.append(sum(1 for c in es if any(isinstance(k, str) for k in c)))
        print('  heavy edges per row', hv)
        cls = defaultdict(list)
        for i, V in enumerate(reps): cls[tuple(dist(V, Fr(1, 2)))].append(i)
        print('  different lists of squared distances', len(cls), 'equal lists', [c for c in cls.values() if len(c) > 1])
        print('  data/vertices%s.json holds the same vertices' % name, [{tuple(map(Fr, p)) for p in t} for t in json.load(open(vfile(name)))['tiles']] == [set(V) for V in reps])
        dm = [float(dist(V, Fr(1, 2))[-1])**.5 for V in reps]; print('  largest over smallest diameter %.3f' % (max(dm)/min(dm))); out[name] = (F, reps, allv)
    F, reps, allv = out['16']; R = FAM['16']; t, d, h = Fr(2, 7), Fr(1, 3), Fr(1, 2)
    ISO = {(9, 18): [(-d, 2*d, 2*d, 0), (2*d, -d, 2*d, 0), (2*d, 2*d, -d, 0), (-t, -t, -t, 1)],
           (14, 19): [(2*d, -d, 2*d, 0), (2*d, 2*d, -d, 0), (-d, 2*d, 2*d, 0), (-t, -t, -t, 1)],
           (16, 17): [(2*d, 2*d, -d, 0), (-d, 2*d, 2*d, 0), (2*d, -d, 2*d, 0), (t, t, t, -1)],
           (4, 19): [(0, 0, h, -h), (0, 0, h, h), (1, 1, 0, 0), (-1, 1, 0, 0)]}
    for (a, b), M in ISO.items():
        ap = lambda v: tuple(dot(r, v) for r in M); pull = lambda f: tuple(sum(f[i]*M[i][j] for i in range(4)) for j in range(4))
        assert pull((1, 1, 1, 0)) == (1, 1, 1, 0); T = [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 0, 1)]
        q = lambda u, v: sum(x*y for x, y in zip(u[:3], v[:3])) + h*u[3]*v[3]; assert all(q(ap(u), ap(v)) == q(u, v) for u in T for v in T)
        assert {ap(v) for v in reps[a]} == set(reps[b]); na = {k for s in reps[a].values() for k in s}; nb = {k for s in reps[b].values() for k in s}; fac = Counter()
        for n in na:
            f = sub(R[a], n); hit = []
            for m in nb:
                g = pull(sub(R[b], m)); r = {Fr(x)/y for x, y in zip(g, f) if y} if all(y or not x for x, y in zip(g, f)) else set()
                if len(r) == 1 and min(r) > 0 and all(x or not y for x, y in zip(g, f)): hit.append((m, min(r)))
            assert len(hit) == 1; fac[(F[n], F[hit[0][0]], str(hit[0][1]))] += 1
        print('isometry', a, '->', b, 'maps the tile onto the tile; (row, row, factor) with factor not 1:', {k: v for k, v in sorted(fac.items()) if k[2] != '1'}, 'neighbours with factor 1:', sum(v for k, v in fac.items() if k[2] == '1'), [k for k in fac if k[2] == '1'] if (a, b) == (4, 19) else '')
    # figures 2 and 3: the drawn points against the exact ones
    def pts(s): return {(round(float(a), 3), round(float(b), 3)) for a, b in re.findall(r'\((-?[\d.]+),(-?[\d.]+)\)', '\n'.join(l for l in s.splitlines() if 'draw' in l))}
    fig = lambda key, i: TEX[:TEX.index(key)].split(r'\begin{tikzpicture}')[i]
    near = lambda A, B: all(any(abs(a[0]-b[0]) < .0011 and abs(a[1]-b[1]) < .0011 for b in B) for a in A)
    sec = pts(fig(r'\caption{The section $z=0$', -1)); wl = pts(fig(r'\caption{The pentagons in an end', -2)); sd = pts(fig(r'\caption{The pentagons in an end', -1))
    xy = lambda v, c: ((float(v[1]-v[0]))*c/2**.5, float(v[2]-(v[0]+v[1])/2)*c*(2/3)**.5)
    cs = 3.4
    ev = {xy(v, cs) for D, v in allv.items() if 'z+' in D}; print('Figure 2, end wall: points drawn', len(wl), 'exact', len(ev), 'agree', near(wl, ev) and near(ev, wl))
    def side(v): return (float(v[1]-v[2])*cs/2**.5, float(v[3])*cs/2**.5)
    sv = {side(v) for D, v in allv.items() if 'l1' in D}; print('Figure 2, side wall: points drawn', len(sd), 'exact', len(sv), 'agree', near(sd, sv) and near(sv, sd))
    S = set()
    for D in {frozenset(c) for D in allv for c in itertools.combinations(D, 3)}:
        e = [v for DD, v in allv.items() if D <= DD]
        if len(e) == 2 and e[0][3]*e[1][3] < 0: s = e[0][3]/(e[0][3]-e[1][3]); S.add(tuple(a+s*(b-a) for a, b in zip(*e)))
    S |= {v for v in allv.values() if v[3] == 0}
    for c in np.arange(6.0, 8.0, .0005):
        Z = {xy(v, c) for v in S}
        if near(sec, Z): print('Figure 3, section z = 0: points drawn', len(sec), 'exact', len(S), 'agree', near(Z, sec)); break
    else: print('Figure 3: no scale fits')
    reg = sum(1 for f in F if f[3] == 0), sum(1 for f in F if f[3] > 0 and frozenset([f, f[:3]+(-f[3],)]) in {frozenset(c) for D in allv for c in itertools.combinations(D, 2)})
    print('Figure 3: tiles with b = 0', reg[0], 'pentagons in the plane z = 0', reg[1])
