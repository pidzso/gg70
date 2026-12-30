# icosahedra_first.py JOB    gluings of icosahedra (Section 8), checked from the data files alone
#
#   sphere   Lemma 8.3: the gluing of 1158 icosahedra in data/sphere_1158.txt
#   folds    Lemma 8.2: the folds of one icosahedron in data/folds.txt
#   fill     Theorem D for the boundary of the 4-simplex: 5 folded icosahedra, 25 copies of the 1158 icosahedra
#   control  two gluings of the sphere exchanged; one fold twisted; one lens left out in each tetrahedron; the 3-torus
#
# A gluing is a list G: for the face number F = 20 t + f (face f of tile t), G[F] is None (free) or (F', p), where corner i of F is
# identified with corner p[i] of F'. Classes of vertices and of directed edges are found by union and find. Integers only.
import collections, itertools, sys
FACES = []
for i in range(5):
    j = (i + 1) % 5
    FACES += [(10, i, j), (11, 5 + j, 5 + i), (j, i, 5 + i), (j, 5 + i, 5 + j)]
EDGE = {}                                   # directed edge (a, b) of the icosahedron -> 0, ..., 59
for f in FACES:
    for i in range(3): EDGE.setdefault((f[i], f[(i + 1) % 3]), len(EDGE))
assert len(EDGE) == 60 and all((b, a) in EDGE for a, b in EDGE) and len({frozenset(f) for f in FACES}) == 20

def read_sphere():
    g = [int(x) for line in open('data/sphere_1158.txt') if line[0] != '#' for x in line.split()]
    return [(n // 3, ((n + 1) % 3, n % 3, (n + 2) % 3)) for n in g]

def read_folds(twist=False):
    """gluing of one tile, free faces with the corners of the tetrahedron, faces for the lenses"""
    G = [None] * 20; free = {}; lens = []
    number = {frozenset(f): n for n, f in enumerate(FACES)}
    for line in open('data/folds.txt'):
        w = line.split()
        if w[0] == '#': continue
        x = [int(a) for a in w[1:]]; f = number[frozenset(x[:3])]
        if w[0] == 'glue':
            to = dict(zip(x[:3], x[3:]))
            if twist: to = dict(zip(x[:3], x[4:] + x[3:4])); twist = False
            h = number[frozenset(x[3:])]
            G[f] = (h, tuple(FACES[h].index(to[a]) for a in FACES[f])); G[h] = (f, tuple(FACES[f].index(next(a for a in to if to[a] == b)) for b in FACES[h]))
        elif w[0] == 'free': free[f] = dict(zip(x[:3], x[3:]))
        else: lens.append(f)
    assert all((G[f] is None) == (f in free) for f in range(20))
    return G, free, lens

def find(p, x):
    while p[x] != x: p[x] = p[p[x]]; x = p[x]
    return x

class Gluing: pass
def analyse(G):
    """classes of vertices and edges, degrees, Euler characteristics of the links"""
    C = len(G) // 20; pv = list(range(12 * C)); pe = list(range(60 * C)); r = Gluing()
    for F, m in enumerate(G):
        if m is None: continue
        H, p = m; assert H != F and G[H][0] == F and all(G[H][1][p[i]] == i for i in range(3))
        t, a, s, b = F // 20, FACES[F % 20], H // 20, FACES[H % 20]
        for i in range(3):
            u, v, x, y = a[i], a[(i + 1) % 3], b[p[i]], b[p[(i + 1) % 3]]
            pv[find(pv, 12 * t + u)] = find(pv, 12 * s + x)
            pe[find(pe, 60 * t + EDGE[u, v])] = find(pe, 60 * s + EDGE[x, y])
            pe[find(pe, 60 * t + EDGE[v, u])] = find(pe, 60 * s + EDGE[y, x])
    r.C, r.v, r.e = C, [find(pv, x) for x in range(12 * C)], [find(pe, x) for x in range(60 * C)]
    r.deg = collections.Counter(r.e)                                   # directed edge class -> number of tile edges
    r.back = {}; r.start = {}; chi = collections.Counter()
    for t in range(C):
        for (a, b), k in EDGE.items():
            c = r.e[60 * t + k]; r.back[c] = r.e[60 * t + EDGE[b, a]]; r.start[c] = r.v[12 * t + a]
    r.reversed = sum(c == d for c, d in r.back.items())
    # link of a vertex: pentagons = tile corners, sides = face corners (a side of two pentagons counts one half for each), vertices =
    # directed edge classes that start there. The pentagons of a class are connected through sides by the definition of the class.
    for x in r.v: chi[x] += 2
    for F, m in enumerate(G):
        for a in FACES[F % 20]: chi[r.v[12 * (F // 20) + a]] -= 1 if m else 2
    for x in r.start.values(): chi[x] += 2
    r.link = {x: c / 2 if c % 2 else c // 2 for x, c in chi.items()}
    r.V, r.E = len(chi), len(r.deg) // 2
    r.F = sum(1 if m else 2 for m in G) // 2
    r.hist = {d: n // 2 for d, n in sorted(collections.Counter(r.deg.values()).items())}
    seen = {0}; st = [0]                                               # is the space connected?
    while st:
        t = st.pop()
        for m in G[20 * t:20 * t + 20]:
            if m and m[0] // 20 not in seen: seen.add(m[0] // 20); st.append(m[0] // 20)
    r.connected = len(seen) == C
    return r
def corners(r, F): return [r.v[12 * (F // 20) + a] for a in FACES[F % 20]]
def edges(r, F): return [r.e[60 * (F // 20) + EDGE[FACES[F % 20][i], FACES[F % 20][(i + 1) % 3]]] for i in range(3)]
def show(name, r):
    print(name + ': tiles', r.C, 'vertices', r.V, 'edges', r.E, 'faces', r.F, '/ connected', r.connected, '/ edges identified with their reverse', r.reversed,
          '/ Euler characteristics of the links', sorted(set(r.link.values())), '/ edges by degree', r.hist, '/ least degree', min(r.hist), flush=True)

# ---------- fundamental group: generators edges, relators faces and the edges of a spanning tree ----------
def reduced(w):
    s = []
    for x in w:
        if s and s[-1] == -x: s.pop()
        else: s.append(x)
    while len(s) > 1 and s[0] == -s[-1]: s = s[1:-1]
    return s
def group(G, r):
    """eliminates generators that occur exactly once in a relator, shortest relators first; returns the numbers before and after"""
    import heapq
    gen = {}
    for c in r.deg:
        if c not in gen: n = len(gen) // 2 + 1; gen[c] = n; gen[r.back[c]] = -n
    rel = []; p = {x: x for x in r.link}
    for c in r.deg:
        a, b = find(p, r.start[c]), find(p, r.start[r.back[c]])
        if a != b: p[a] = b; rel.append([gen[c]])
    rel += [[gen[c] for c in edges(r, F)] for F, m in enumerate(G) if m is None or F < m[0]]
    N, M = len(gen) // 2, len(rel)
    R = {i: reduced(w) for i, w in enumerate(rel)}
    R = {i: w for i, w in R.items() if w}
    occ = {}
    for i, w in R.items():
        for x in w: occ.setdefault(abs(x), set()).add(i)
    heap = [(len(w), i) for i, w in R.items()]; heapq.heapify(heap); gone = 0
    while heap:
        n, i = heapq.heappop(heap)
        if i not in R or len(R[i]) != n: continue
        w = R[i]; cnt = collections.Counter(map(abs, w))
        once = [x for x in w if cnt[abs(x)] == 1]
        if not once: continue
        x = min(once, key=lambda y: (sum(R[j].count(y) + R[j].count(-y) for j in occ[abs(y)]), abs(y)))
        k = w.index(x); new = [-y for y in reversed(w[k + 1:] + w[:k])]            # x = new
        if x < 0: x, new = -x, [-y for y in reversed(new)]
        inv = [-y for y in reversed(new)]; gone += 1
        for y in cnt: occ[y].discard(i)
        del R[i]
        for j in list(occ[x]):
            old = R.pop(j)
            for y in set(map(abs, old)): occ[y].discard(j)
            q = reduced([z for y in old for z in (new if y == x else inv if y == -x else [y])])
            if q:
                R[j] = q; heapq.heappush(heap, (len(q), j))
                for y in set(map(abs, q)): occ[y].add(j)
    return N, M, N - gone, len(R)

# ---------- Theorem D ----------
def assemble(tets, B1, free):
    """one folded tile for each tetrahedron; free faces with the same corners are glued"""
    G = [m and (m[0] + 20 * t, m[1]) for t in range(len(tets)) for m in B1]; at = {}
    for t, T in enumerate(tets):
        for f in free: at.setdefault(frozenset(T[free[f][a]] for a in FACES[f]), []).append((t, f))
    for (t, f), (s, h) in at.values():
        A, B = [tets[t][free[f][a]] for a in FACES[f]], [tets[s][free[h][a]] for a in FACES[h]]
        G[20 * t + f] = (20 * s + h, tuple(B.index(x) for x in A)); G[20 * s + h] = (20 * t + f, tuple(A.index(x) for x in B))
    return G
def insert(G, faces, P, a):
    """Lemma 8.4: the gluing P, cut open at its face a, is put into every given face of G"""
    G = list(G); b, pb = P[a]
    for F in faces:
        n = len(G); H, p = G[F]
        G += [(m[0] + n, m[1]) for m in P]
        G[F] = (n + a, (0, 1, 2)); G[n + a] = (F, (0, 1, 2))
        q = [0] * 3
        for i in range(3): q[p[i]] = pb[i]           # corner p[i] of H and corner pb[i] of b
        G[H] = (n + b, tuple(q)); G[n + b] = (H, tuple(q.index(i) for i in range(3)))
    return G
def face_a(P, r): return next(F for F in range(len(P)) if len(set(corners(r, F))) == 3)
def folded(G, free, lens):
    r = analyse(G)
    show('folded icosahedron', r)
    name = lambda v: '{' + ','.join(map(str, v)) + '}'
    print('  classes of vertices', ' '.join(name([v for v in range(12) if r.v[v] == c]) for c in sorted(set(r.v), key=r.v.index)))
    print('  Euler characteristic', r.V - r.E + r.F - r.C, '/ corners of the free faces:', len({c for f in free for c in corners(r, f)}), 'classes,',
          len({frozenset(corners(r, f)) for f in free}), 'different triples / faces with three different corners', sum(len(set(corners(r, f))) == 3 for f in range(20)))
    outer = {c for f in free for c in edges(r, f)}; outer |= {r.back[c] for c in outer}
    inner = sorted({min(c, r.back[c]) for c in r.deg if c not in outer}, key=lambda c: r.deg[c])
    print('  degrees of the inner edges', [r.deg[c] for c in inner], '/ of the outer edges', sorted(r.deg[c] for c in outer)[::2])
    low = {c for c in inner if r.deg[c] < 3}
    print('  inner edges of degree less than 3 on each lens triangle', [len({min(c, r.back[c]) for c in edges(r, f)} & low) for f in lens],
          '/ together', len({min(c, r.back[c]) for f in lens for c in edges(r, f)} & low), 'of', len(low), '/ lens triangles are different inner faces',
          len({min(f, G[f][0]) for f in lens if G[f]}) == len(lens))

job = sys.argv[1]
B1, free, lens = read_folds()
S4 = list(itertools.combinations(range(5), 4))       # boundary of the 4-simplex
if job == 'sphere':
    P = read_sphere(); r = analyse(P); show('sphere', r)
    a = face_a(P, r)
    print('  pairs of faces', len(P) // 2, '/ V - E + F - C', r.V - r.E + r.F - r.C, '/ face a = face', a % 20, 'of tile', a // 20, 'has', len(set(corners(r, a))),
          'different corners, its edges have degree', [r.deg[c] for c in edges(r, a)])
    print('  fundamental group: %d generators, %d relators; after elimination %d generators, %d relators' % group(P, r))
elif job == 'folds':
    folded(B1, free, lens)
elif job == 'fill':
    P = read_sphere(); a = face_a(P, analyse(P))
    G = assemble(S4, B1, free); show('5 folded icosahedra', analyse(G))
    G = insert(G, [20 * t + f for t in range(5) for f in lens], P, a); r = analyse(G); show('25 lenses inserted', r)
    print('  V - E + F - C', r.V - r.E + r.F - r.C)
elif job == 'control':
    P = read_sphere(); a = face_a(P, analyse(P))
    Q = list(P); x, y = 20 * 19 + 12, 20 * 700 + 3; (X, p), (Y, q) = Q[x], Q[y]          # x-X, y-Y become x-Y, y-X
    Q[x], Q[Y], Q[y], Q[X] = (Y, q), (x, Q[Y][1]), (X, p), (y, Q[X][1])
    show('control, two gluings of the sphere exchanged', analyse(Q))
    print('control, first fold twisted:'); folded(*read_folds(twist=True))
    G = assemble(S4, B1, free)
    G = insert(G, [20 * t + f for t in range(5) for f in lens[1:]], P, a); show('control, one lens left out in each tetrahedron', analyse(G))
    T = []                                           # 3-torus: 3 x 3 x 3 cubes, six tetrahedra each
    for c in itertools.product(range(3), repeat=3):
        for w in itertools.permutations(range(3)):
            q = list(c); t = [tuple(q)]
            for i in w: q[i] = (q[i] + 1) % 3; t.append(tuple(q))
            T.append(t)
    G = assemble(T, B1, free); r = analyse(G); show('control, 3-torus from 162 folded icosahedra', r)
    print('  fundamental group: %d generators, %d relators; after elimination %d generators, %d relators' % group(G, r))
