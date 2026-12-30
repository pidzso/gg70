# The tiling with 15 shapes (Theorem 5.5) from data/certificate15.json: dodecahedra, common 2-faces, volume, classes; the five isometries,
# the two matrices being read from gg70-dodecahedra.tex; the functions L, condition (N), the factors mu_n and the dimension 8. Exact.
# usage: python certificate15.py [bad | badiso]   controls: bad moves one vertex by 1e-6, badiso changes one matrix entry by 1/7852
import json, re, os, sys, itertools
from fractions import Fraction as Fr
from collections import Counter, defaultdict, deque
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
W = os.path.dirname(os.path.abspath(__file__)); BAD = 'bad' in sys.argv
d = json.load(open(os.path.join(W, 'data', 'certificate15.json'))); g = Fr(d['g']); assert g == Fr(800, 961)
T = [[tuple(Fr(x) for x in p) for p in t] for t in d['tiles']]
if BAD: print('control: one vertex moved by 1e-6'); v = T[7][3]; T[7][3] = (v[0], v[1], v[2], v[3] + Fr(1, 10**6))
print('longest coordinate, characters', max(len(x) for t in d['tiles'] for p in t for x in p))
dot = lambda a, b: sum(x*y for x, y in zip(a, b)); sub = lambda a, b: tuple(x-y for x, y in zip(a, b))
def det3(a, b, c): return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
def plane(p, q, r):  # linear form on (l1,l2,l3,z) that vanishes at p, q, r
    M = [p, q, r]; f = []
    for j in range(4): c = [i for i in range(4) if i != j]; f.append((-1)**j * det3(*[[m[i] for i in c] for m in M]))
    s = sum(map(abs, f)); return None if s == 0 else tuple(x/s for x in f)
def facets(V):
    out = {}; seen = set()
    F = [[float(x) for x in v] for v in V]
    for t in itertools.combinations(range(20), 3):
        if any(set(t) <= s for s in seen): continue
        f = plane(*[V[i] for i in t]); assert f
        ff = [float(x) for x in f]; q = [sum(a*b for a, b in zip(ff, v)) for v in F]
        if min(q) < -1e-9 and max(q) > 1e-9: continue
        val = [dot(f, v) for v in V]
        if min(val) < 0 < max(val): continue
        if max(val) <= 0: f = tuple(-x for x in f)
        s = frozenset(i for i in range(20) if val[i] == 0); seen.add(s); out[s] = f
    return out
FC = []
for t in T:
    assert len(set(t)) == 20 and all(p[0]+p[1]+p[2] == 1 and min(p[:3]) >= 0 and abs(p[3]) <= 1 for p in t)
    f = facets(t); assert len(f) == 12 and all(len(s) == 5 for s in f), ('facets', len(f), Counter(map(len, f)))
    assert set(Counter(i for s in f for i in s).values()) == {3}; FC.append(f)
print('20 convex dodecahedra')
G = [(p, s) for p in itertools.permutations(range(3)) for s in (1, -1)]; act = lambda v, y: (v[y[0][0]], v[y[0][1]], v[y[0][2]], y[1]*v[3])
tiles = {}   # vertex set -> (orbit, facets as {vertex set: form})
for o, t in enumerate(T):
    for y in G:
        im = [act(v, y) for v in t]; key = frozenset(im)
        if key not in tiles: tiles[key] = (o, {frozenset(im[i] for i in s): act(f, y) for s, f in FC[o].items()}, y)
print('tiles', len(tiles), 'per orbit', [sum(1 for x in tiles.values() if x[0] == i) for i in range(20)])
at = defaultdict(list)
for k, (o, f, y) in tiles.items():
    for s in f: at[s].append(k)
isw = lambda s: any(all(v[i] == 0 for v in s) for i in range(3)) or all(v[3] == 1 for v in s) or all(v[3] == -1 for v in s)
inn = [s for s in at if len(at[s]) == 2]; wal = [s for s in at if len(at[s]) == 1]; assert all(map(isw, wal)) and not any(map(isw, inn))
for s in inn: a, b = (tiles[k][1][s] for k in at[s]); assert a == tuple(-x for x in b)
print('common 2-faces inside the prism', len(inn), 'in the walls', len(wal))
vol = Fr(0)
for o, t in enumerate(T):
    c = t[0]; m = sum(1 for x in tiles.values() if x[0] == o); w = Fr(0)
    for s in FC[o]:
        if 0 in s: continue
        # order the pentagon by common facets
        L = list(s); adj = {i: [j for j in L if j != i and sum(i in q and j in q for q in FC[o]) == 2] for i in L}; cyc = [L[0], adj[L[0]][0]]
        while len(cyc) < 5: cyc.append(next(j for j in adj[cyc[-1]] if j != cyc[-2]))
        for i in range(1, 4):
            q = [sub(t[j], c) for j in (cyc[0], cyc[i], cyc[i+1])]; w += abs(det3(*[(x[0], x[1], x[3]) for x in q]))
    vol += m*w/6
print('volume over volume of P', vol / (Fr(1, 2)*2))
q2 = lambda a, b: sum(x*x for x in sub(a, b)[:3]) + g*(a[3]-b[3])**2
cls = defaultdict(list)
for i, t in enumerate(T): cls[tuple(sorted(q2(a, b) for a, b in itertools.combinations(t, 2)))].append(i)
print('different lists of squared distances', len(cls), 'equal lists', [c for c in cls.values() if len(c) > 1])
TEX = open(os.path.join(W, 'gg70-dodecahedra.tex'), encoding='utf-8').read(); blk = TEX[TEX.index(r'4\to19:\ \begin{pmatrix}'):TEX.index('For these isometries and suitable factors')]
def rd(s):
    m = []
    for r in s.split(r'\\'):
        row = []
        for c in re.sub(r'^\[2pt\]', '', r.strip()).split('&'):
            c = c.strip(); sg = -1 if c.startswith('-') else 1; k = re.search(r'\\frac(\{?)(\d+)\}?\{(\d+)\}', c) or re.search(r'\\frac(\d)(\d)()', c)
            if r'\frac' in c:
                k = re.search(r'\\frac(?:\{(\d+)\}|(\d))\{?(\d+)\}?', c); row.append(sg*Fr(int(k.group(1) or k.group(2)), int(k.group(3))))
            else: row.append(sg*Fr(int(c.lstrip('-'))))
        m.append(tuple(row))
    return m
P = [rd(x) for x in re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', blk, re.S)]; t, e = Fr(7, 33), Fr(1, 3)
ISO = {(9, 18): [(-e, 2*e, 2*e, 0), (2*e, -e, 2*e, 0), (2*e, 2*e, -e, 0), (-t, -t, -t, 1)], (14, 19): [(2*e, -e, 2*e, 0), (2*e, 2*e, -e, 0), (-e, 2*e, 2*e, 0), (-t, -t, -t, 1)],
       (16, 17): [(2*e, 2*e, -e, 0), (-e, 2*e, 2*e, 0), (2*e, -e, 2*e, 0), (t, t, t, -1)], (4, 19): P[0], (10, 16): P[1]}
if 'badiso' in sys.argv: print('control: one entry of the matrix 10 -> 16 changed'); ISO[(10, 16)] = [tuple(x + (Fr(1, 7852) if (i, j) == (0, 2) else 0) for j, x in enumerate(r)) for i, r in enumerate(P[1])]
for (a, b), M in ISO.items():
    ap = lambda v: tuple(dot(r, v) for r in M); B = [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 0, 1)]; q = lambda u, v: dot(u[:3], v[:3]) + g*u[3]*v[3]
    ok = [all(sum(M[i][j] for i in range(3)) == (j < 3) for j in range(4)), all(q(ap(u), ap(v)) == q(u, v) for u in B for v in B), {ap(v) for v in T[a]} == set(T[b])]
    print('printed map', a, '->', b, 'preserves the sum, isometry, tile to tile', ok); assert all(ok), 'the printed map fails'
# functions L on all 115 tiles from the planes alone
K = list(tiles); nb = {k: {} for k in K}
for s in inn: a, b = at[s]; nb[a][b] = tiles[a][1][s]; nb[b][a] = tiles[b][1][s]
L = {}; k0 = K[0]; k1 = next(iter(nb[k0])); L[k0] = (Fr(0),)*4; L[k1] = tuple(-x for x in nb[k0][k1]); dq = deque([k0, k1])
def join(c, a, b):   # L_a - x h_ac = L_b - y h_bc
    h, k, r = nb[a][c], nb[b][c], sub(L[a], L[b])
    for i, j in itertools.combinations(range(4), 2):
        D = -h[i]*k[j] + k[i]*h[j]
        if D: x = (-r[i]*k[j] + k[i]*r[j])/D; return sub(L[a], tuple(x*z for z in h))
while dq:
    a = dq.popleft()
    for c in nb[a]:
        if c in L: continue
        b = next((b for b in nb[a] if b in L and c in nb[b]), None)
        if b is not None: L[c] = join(c, a, b); dq.append(c); dq.append(a)
assert len(L) == 115; pos = True
for a in K:
    for b, h in nb[a].items():
        D = sub(L[a], L[b]); i = next(i for i in range(4) if h[i]); x = D[i]/h[i]; assert x != 0 and D == tuple(x*z for z in h); pos &= (x > 0)
print('functions L exist, factors all positive', pos)
av = [sum(sum(L[k][:3]) for k in K)]; orb = lambda y, k: frozenset(act(v, y) for v in k)
shift = {y: {sub(L[orb(y, k)], act(L[k], y)) for k in K} for y in G}; assert all(len(s) == 1 for s in shift.values())
# average over D of the shift makes the family invariant
A = [Fr(0)]*4
for y in G:
    s = next(iter(shift[y]))
    for i in range(4): A[i] += s[i]/12
L = {k: sub(L[k], tuple(A)) for k in K}; assert all(L[orb(y, k)] == act(L[k], y) for y in G for k in K); print('invariant after adding one affine function')
vs = defaultdict(set)
for k in K:
    for v in k: vs[v].add(k)
WL = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (1, 1, 1, -1), (1, 1, 1, 1)]
okN = True
for v, S in vs.items():
    vals = {k: dot(L[k], v) for k in K}; m = max(vals.values()); w0 = sum(dot(w, v) == 0 for w in WL); okN &= {k for k in K if vals[k] == m} == S and len(S)+w0 == 4
print('vertices', len(vs), 'condition (N)', okN)
rep = [frozenset(t) for t in T]; mus = {}
for (a, b), M in ISO.items():
    ka, kb = rep[a], rep[b]; pull = lambda f: tuple(sum(f[i]*M[i][j] for i in range(4)) for j in range(4)); im = {frozenset(tuple(dot(r, v) for r in M) for v in s): s for s in tiles[ka][1]}
    assert set(im) == set(tiles[kb][1]) and not any(isw(s) for s in list(im) + list(im.values()))
    for s2, s1 in im.items():
        n = next(k for k in at[s1] if k != ka); m = next(k for k in at[s2] if k != kb); f = pull(sub(L[kb], L[m])); h = sub(L[ka], L[n]); i = next(i for i in range(4) if h[i]); x = f[i]/h[i]; assert x > 0 and f == tuple(x*z for z in h); mus.setdefault((a, b), []).append((n, m, x))
    print('factors', a, '->', b, '(row, row, factor or its number of characters)', sorted({(tiles[n][0], tiles[m][0], str(x) if len(str(x)) < 40 else len(str(x))) for n, m, x in mus[(a, b)]}))
# coordinates of invariant families: basis for each orbit = forms invariant under the stabiliser
basis = []
for o in range(20):
    st = [y for y in G if orb(y, rep[o]) == rep[o]]; E = [tuple(Fr(int(i == j)) for i in range(4)) for j in range(4)]; B = []
    for e0 in E:
        f = tuple(sum(act(e0, y)[i] for y in st) for i in range(4))
        # keep independent ones (the averages of unit forms are parallel or independent here)
        if any(f) and not any(all(f[i]*b[j] == f[j]*b[i] for i in range(4) for j in range(4)) for b in B): B.append(f)
    basis += [(o, f) for f in B]
print('dimension of the space of invariant families', len(basis))
yof = {k: tiles[k][2] for k in K}
def coef(k): return [act(f, yof[k]) if o == tiles[k][0] else None for o, f in basis]
def rows(pairs):
    R = []
    for (a, b) in pairs:
        M = ISO[(a, b)]; pull = lambda f: tuple(sum(f[i]*M[i][j] for i in range(4)) for j in range(4))
        ca, cb = coef(rep[a]), coef(rep[b])
        for n, m, x in mus[(a, b)]:
            cn, cm = coef(n), coef(m); z = (Fr(0),)*4; col = []
            for j in range(len(basis)):
                p = pull(sub(cb[j] or z, cm[j] or z)); r = sub(ca[j] or z, cn[j] or z); col.append(tuple(u - x*w for u, w in zip(p, r)))
            for i in range(4): R.append([c[i] for c in col])
    return R
def rank(R):
    R = [r[:] for r in R]; rk = 0
    for c in range(len(R[0])):
        k = next((k for k in range(rk, len(R)) if R[k][c]), None)
        if k is None: continue
        R[rk], R[k] = R[k], R[rk]; p = R[rk][c]; R[rk] = [x/p for x in R[rk]]
        for j in range(rk+1, len(R)):
            f = R[j][c]
            if f: R[j] = [x - f*y for x, y in zip(R[j], R[rk])]
        rk += 1
    return rk
R = rows(list(ISO)); rk = rank(R); print('equations', len(R), 'rank over Q', rk, 'solution space of dimension', len(basis)-rk)
r4 = rank(rows([p for p in ISO if p != (10, 16)])); print('without 10 -> 16: dimension', len(basis)-r4)
# Theorem 4.3(b) on this example: families with the same tiles form a space of dimension 2 (mod a prime, upper bound for the rational dimension)
p = 2**61 - 1; md = lambda x: x.numerator % p * pow(x.denominator, -1, p) % p; Q = []
for a in rep:
    ca = coef(a); z = (Fr(0),)*4
    for n, h in nb[a].items():
        cn = coef(n); s = next(s for s in tiles[a][1] if s in tiles[n][1])
        for v in list(s)[:3]: Q.append([md(dot(sub(ca[j] or z, cn[j] or z), v)) for j in range(len(basis))])
rk = 0
for c in range(len(basis)):
    k = next((k for k in range(rk, len(Q)) if Q[k][c]), None)
    if k is None: continue
    Q[rk], Q[k] = Q[k], Q[rk]; iv = pow(Q[rk][c], -1, p); Q[rk] = [x*iv % p for x in Q[rk]]
    for j in range(rk+1, len(Q)):
        f = Q[j][c]
        if f: Q[j] = [(x - f*y) % p for x, y in zip(Q[j], Q[rk])]
    rk += 1
print('Theorem 4.3(b) for this family: families with the same tiles have dimension at most', len(basis)-rk)
print('ACCEPTED')
