# cell120_fill.py            the 116 facets of the 120-cell away from a vertex x (Corollary 7.3(b))
# cell120_fill.py control    four corners that are no cell of the 600-cell; and the filling without the symmetries
#
# The symmetries of the 120-cell that fix x induce all 24 permutations of the four facets at x. So the 116 dodecahedra fill the
# tetrahedra of any simplicial complex, without colours: two examples are built, and every pair of tiles that meet is tested.
# The 120-cell is taken as the dual of the 600-cell. Exact arithmetic with numbers a + b*phi, stored as pairs; coordinates doubled.
import itertools, sys
from collections import defaultdict, Counter
CONTROL = sys.argv[1:] == ['control']

def mul(x, y):  # (a+b phi)(c+d phi), phi^2 = phi+1
    a, b = x; c, d = y
    return (a * c + b * d, a * d + b * c + b * d)
def dot(u, v):
    s = [0, 0]
    for x, y in zip(u, v):
        p = mul(x, y); s[0] += p[0]; s[1] += p[1]
    return tuple(s)

Z, O, T, PH, IP = (0, 0), (1, 0), (2, 0), (0, 1), (-1, 1)   # 0,1,2,phi,1/phi
neg = lambda x: (-x[0], -x[1])
V = set()
for i in range(4):
    for s in (T, neg(T)):
        v = [Z] * 4; v[i] = s; V.add(tuple(v))
for s in itertools.product((O, neg(O)), repeat=4):
    V.add(tuple(s))
def even(p):
    return sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0
for p in itertools.permutations(range(4)):
    if even(p):
        for s in itertools.product((1, -1), repeat=3):
            base = [PH if s[0] > 0 else neg(PH), O if s[1] > 0 else neg(O), IP if s[2] > 0 else neg(IP), Z]
            v = [None] * 4
            for i in range(4): v[p[i]] = base[i]
            V.add(tuple(v))
V = sorted(V); assert len(V) == 120
adj = {i: {j for j in range(120) if dot(V[i], V[j]) == (0, 2)} for i in range(120)}   # 4 cos 36 = 2 phi
assert all(len(a) == 12 for a in adj.values())
tet = []
for a in range(120):
    for b in adj[a]:
        if b > a:
            for c in adj[a] & adj[b]:
                if c > b:
                    for d in adj[a] & adj[b] & adj[c]:
                        if d > c: tet.append(frozenset((a, b, c, d)))
assert len(tet) == 600
# 120-cell: vertices = tet, edges = triangles, 2-faces = edges of the 600-cell, tiles = its vertices
tri = {frozenset(c) for t in tet for c in itertools.combinations(t, 3)}
edg = {frozenset(c) for t in tet for c in itertools.combinations(t, 2)}
x = tet[0]
# cells of the 120-cell are named by the simplex of the 600-cell; a cell contains x iff the simplex is in x.
cells = [c for c in tet if c != x] + [c for c in tri if not c <= x] + [c for c in edg if not c <= x]
corner = sorted(x)
tiles = [a for a in range(120) if a not in x]
assert len(tiles) == 116
# R_i: cells not containing x of the tile corner[i], that is simplices that contain corner[i]
I = {c: frozenset(i for i in range(4) if corner[i] in c) for c in cells}
def symmetries(corner):
    """(permutation of the four corners, permutation of the 120 vertices) for every symmetry of the 600-cell that maps the set of the
    corners to itself; a vertex is given by its products with the corners, which are linearly independent"""
    gram = [[dot(V[a], V[b]) for b in range(120)] for a in corner]
    key = {tuple(gram[i][v] for i in range(4)): v for v in range(120)}
    assert len(key) == 120
    sym = []
    for p in itertools.permutations(range(4)):
        m = [key.get(tuple(gram[p[i]][v] for i in range(4))) for v in range(120)]
        if None in m or not all(m[b] in adj[m[a]] for a in range(120) for b in adj[a]): continue
        assert all(m[corner[p[i]]] == corner[i] for i in range(4))
        sym.append(([p.index(j) for j in range(4)], m))      # corner j goes to corner p.index(j)
    return sym
sym = symmetries(corner)
print("permutations of the four facets at x that are induced by symmetries of the 120-cell:", len(sym), "of 24")
if CONTROL:
    # corner 0 is replaced by a vertex y next to two of the other corners only
    y = next(v for v in range(120) if v not in x and [v in adj[c] for c in corner[1:]] == [True, True, False])
    print("control: the same count for four corners that are no cell:", len(symmetries([y] + corner[1:])), "of 24")
    sym = [t for t in sym if t[0] == [0, 1, 2, 3]]
    print("control: the filling below uses only the identity")
image = [(q, {c: frozenset(m[a] for a in c) for c in cells}) for q, m in sym]
sig = {c: tuple(sorted(c)) for c in cells}
loc = {a: sorted((c for c in cells if a in c), key=len) for a in tiles}   # 2-faces (len 2), edges (3), vertices (4)
size = {c: sum(1 for e in loc[next(iter(set(c) - set(x)))] if c <= e) for c in cells}
# distinct images of a boundary cell with the way the colours move: name of a cell in simplex s (ordered tuple of 4 vertices)
def name(s, c, i):
    if not i:
        return (s, sig[c])
    best = None
    for q, im in image:
        d = im[c]
        lab = [None] * 4
        for j in range(4):
            if j not in i: lab[q[j]] = s[j]
        cand = (tuple(-1 if a is None else a for a in lab), sig[d])
        if best is None or cand < best: best = cand
    return best

def check(K, title):
    assert len({frozenset(s) for s in K}) == len(K)
    ids, at, rows, nsub, dims = {}, [], [], [], []
    for s in K:
        glob = {}
        for c in cells:
            nm = name(s, c, I[c])
            if nm not in ids:
                ids[nm] = len(ids); at.append([]); nsub.append(size[c]); dims.append(4 - len(c))
            glob[c] = ids[nm]
        assert len(set(glob.values())) == len(glob)
        for a in tiles:
            row = [glob[c] for c in loc[a]]
            for q in row: at[q].append(len(rows))
            rows.append(row)
    pairs = bad = 0
    for n, row in enumerate(rows):
        cnt, top = {}, {}
        for q in row:
            for u in at[q]:
                if u > n:
                    if u in cnt: cnt[u] += 1
                    else: cnt[u] = 1; top[u] = q
        pairs += len(cnt); bad += sum(cnt[u] != nsub[top[u]] for u in cnt)
    d2 = Counter(len(at[q]) for q in range(len(at)) if dims[q] == 2)
    d1 = Counter(len(at[q]) for q in range(len(at)) if dims[q] == 1)
    chi = sum((-1) ** k for k in dims) - len(rows)
    # links: V - E + F = 2
    L = defaultdict(lambda: [set(), set(), 0])
    for n, row in enumerate(rows):
        a = tiles[n % 116]
        for k, c in enumerate(loc[a]):
            if len(c) == 4:
                y = L[row[k]]; y[2] += 1
                for m, e in enumerate(loc[a]):
                    if e < c: y[0 if len(e) == 3 else 1].add(row[m])
    bl = sum(len(y[0]) - len(y[1]) + y[2] != 2 for y in L.values())
    print(title, "/ tetrahedra", len(K), "/ dodecahedra", len(rows), "/ pairs that meet", pairs, "bad pairs", bad, "/ 2-faces in n tiles", dict(d2),
          "/ edges in n tiles", dict(sorted(d1.items())), "/ Euler characteristic", chi, "/ bad vertex links", bl, flush=True)

# boundary of the 4-simplex: 5 tetrahedra, no 4-colouring of the vertices
check([tuple(sorted(set(range(5)) - {i})) for i in range(5)], "3-sphere, boundary of the 4-simplex")
# 15-vertex 3-torus: Kuhn simplices of Z^3 modulo the kernel of (a,b,c) -> a+2b+4c mod 15
K = set()
for v in range(15):
    for p in itertools.permutations((1, 2, 4)):
        K.add(tuple(sorted((v, (v + p[0]) % 15, (v + p[0] + p[1]) % 15, (v + 7) % 15))))
check(sorted(K), "3-torus with 15 vertices")
