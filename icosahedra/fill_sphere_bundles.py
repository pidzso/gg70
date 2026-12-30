# fill_sphere_bundles.py CASE[:n] ...    blocks of tiles (Definition 6.1) and strict decompositions of bundles over the circle
#
# For every CASE a block C is built from a strict decomposition D of the 3-sphere, and the conditions (F1), (F2), (F3) are tested for all
# tiles, pairs of tiles and pairs of cells, together with the pattern of the four discs R_0, ..., R_3. With ":n" the barycentric
# subdivision of a triangulated bundle over the circle with fibre a 2-sphere is filled with the block (Lemma 6.2): the complex has n
# vertices, and its tetrahedra lie in the boundaries of the 4-simplices {i, ..., i+4} mod n. Then every pair of tiles that meet is
# tested for meeting in one common face, and the edges and vertex links are tested.
# All data are finite sets of integers and names; there is no floating point.
import collections, itertools, sys
fs = frozenset

def cells_of(facets):
    """all cells of a strict decomposition given by the vertex sets of its tiles: all intersections, with dimension by chains"""
    S = set(facets); new = set(facets)
    while new:
        nxt = set()
        for a in new:
            for b in facets:
                c = a & b
                if c and c not in S: nxt.add(c)
        S |= nxt; new = nxt
    dim = {}
    for c in sorted(S, key=len):
        dim[c] = 0 if len(c) == 1 else 1 + max((dim[d] for d in dim if d < c), default=-1)
    return dim

# ---------- decompositions of the 3-sphere: boundary complexes of convex 4-polytopes ----------
def cell8():
    V = list(itertools.product((0, 1), repeat=4))
    return [fs(i for i, v in enumerate(V) if v[k] == s) for k in range(4) for s in (0, 1)]
def cell24():
    V = []
    for i, j in itertools.combinations(range(4), 2):
        for a in (1, -1):
            for b in (1, -1):
                v = [0]*4; v[i] = a; v[j] = b; V.append(tuple(v))
    F = [fs(k for k, v in enumerate(V) if v[i] == s) for i in range(4) for s in (1, -1)]
    F += [fs(k for k, v in enumerate(V) if sum(x*y for x, y in zip(v, n)) == 2) for n in itertools.product((1, -1), repeat=4)]
    assert len(F) == 24 and all(len(f) == 6 for f in F)
    return F
def cube_bipyramid():                       # 12 square pyramids; no vertex lies in four tiles only
    V = list(itertools.product((0, 1), repeat=3))
    return [fs([i for i, v in enumerate(V) if v[k] == s] + [8+a]) for k in range(3) for s in (0, 1) for a in (0, 1)]
def duoprism(n):                            # 2n prisms over the n-gon
    p = lambda i, j: (i % n)*n + (j % n)
    return [fs(p(i+a, j) for a in (0, 1) for j in range(n)) for i in range(n)] + \
           [fs(p(i, j+a) for a in (0, 1) for i in range(n)) for j in range(n)]
def cell120():                              # dual of the 600-cell; doubled coordinates a + b tau as pairs (a, b)
    mul = lambda p, q: (p[0]*q[0] + p[1]*q[1], p[0]*q[1] + p[1]*q[0] + p[1]*q[1])
    V = set()
    for i in range(4):
        for s in (2, -2):
            v = [(0, 0)]*4; v[i] = (s, 0); V.add(tuple(v))
    for e in itertools.product((1, -1), repeat=4): V.add(tuple((x, 0) for x in e))
    base = [(0, 0), (1, 0), (0, 1), (-1, 1)]          # 0, 1, tau, 1/tau = tau - 1
    for perm in itertools.permutations(range(4)):
        if sum(perm[a] > perm[b] for a in range(4) for b in range(a+1, 4)) % 2: continue
        for e in itertools.product((1, -1), repeat=4):
            V.add(tuple((base[perm[k]][0]*e[k], base[perm[k]][1]*e[k]) for k in range(4)))
    V = sorted(V); assert len(V) == 120
    adj = collections.defaultdict(set)
    for i in range(120):
        for j in range(i):
            s = [0, 0]
            for x, y in zip(V[i], V[j]):
                m = mul(x, y); s[0] += m[0]; s[1] += m[1]
            if s == [0, 2]: adj[i].add(j); adj[j].add(i)      # inner product 4 cos 36 = 2 tau
    T = [(a, b, c, d) for a in range(120) for b in adj[a] if b > a for c in adj[a] & adj[b] if c > b
         for d in adj[a] & adj[b] & adj[c] if d > c]
    assert len(T) == 600
    return [fs(k for k, t in enumerate(T) if v in t) for v in range(120)]

# ---------- the division of Lemma 6.4 ----------
def two_faces(t, dim): return [c for c in dim if dim[c] == 2 and c < t]

def division(t0, dim):
    """2-face of t0 -> number of its disc: r_0 and r_1 are adjacent faces, the rest is cut by a shortest path"""
    F2 = two_faces(t0, dim); E = [c for c in dim if dim[c] == 1 and c < t0]
    F = F2[0]; bc = next(e for e in E if e < F); G = next(g for g in F2 if g != F and bc < g)
    nb = collections.defaultdict(set)
    for e in E:
        u, v = tuple(e)
        if not (e & bc): nb[u].add(v); nb[v].add(u)
    A = F - bc; B = G - bc
    prev = {a: None for a in A}; queue = collections.deque(sorted(A)); end = None
    while queue:
        u = queue.popleft()
        if u in B: end = u; break
        for v in sorted(nb[u]):
            if v not in prev: prev[v] = u; queue.append(v)
    path = [end]
    while prev[path[-1]] is not None: path.append(prev[path[-1]])
    cut = {fs(x) for x in zip(path, path[1:])}
    col = {F: 0, G: 1}; c = 2
    for f in F2:
        if f in col: continue
        col[f] = c; st = [f]
        while st:
            x = st.pop()
            for y in F2:
                if y not in col and len(x & y) == 2 and (x & y) in dim and (x & y) not in cut: col[y] = c; st.append(y)
        c += 1
    assert c == 4, c
    return col

def isomorphism(facesA, facesB):
    """vertex bijection A -> B that carries 2-faces to 2-faces"""
    A = sorted(set().union(*facesA)); B = sorted(set().union(*facesB)); FB = set(facesB)
    def ok(m):
        for f in facesA:
            im = [m[v] for v in f if v in m]
            if len(im) == len(f):
                if fs(im) not in FB: return False
            elif len(im) >= 1 and not any(len(g) == len(f) and set(im) <= g for g in facesB): return False
        return True
    order = []
    while len(order) < len(A):
        rest = [v for v in A if v not in order]
        order.append(max(rest, key=lambda v: sum(len(set(f) & set(order)) > 0 for f in facesA if v in f)))
    def rec(k, m):
        if k == len(order): return dict(m)
        for b in B:
            if b in m.values(): continue
            m[order[k]] = b
            if ok(m):
                r = rec(k+1, m)
                if r: return r
            del m[order[k]]
        return None
    return rec(0, {})

# ---------- the blocks: list of tiles, and boundary 2-face -> number of its disc ----------
def block(D):                               # Proposition 6.6
    dim = cells_of(D); t0 = D[0]; F0 = two_faces(t0, dim)
    col = division(t0, dim)
    nxt = max(set().union(*D)) + 1
    tiles = []; R = {}; near = []
    for p in F0:
        tp = next(t for t in D if t != t0 and p < t); near.append(tp)
        m = dict(isomorphism(F0, two_faces(tp, dim)))
        for v in sorted(set().union(*D)):
            if v not in m: m[v] = nxt; nxt += 1
        img = lambda c: fs(m[v] for v in c)
        q = next(f for f in F0 if img(f) == p)
        T = next(t for t in D if t != t0 and q < t)       # the image of T is the tile T_p
        tiles += [img(t) for t in D if t != t0 and t != T]
        for f in two_faces(T, dim):
            if f != q: R[img(f)] = col[p]
    assert len(set(near)) == len(F0)
    return tiles + [t for t in D if t != t0 and t not in near], R
def block_simple_vertex(D):                 # Proposition 7.1
    dim = cells_of(D)
    x = next(v for v in set().union(*D) if sum(v in t for t in D) == 4)
    T = [t for t in D if x in t]
    return [t for t in D if x not in t], {f: i for i in range(4) for f in two_faces(T[i], dim) if x not in f}
def minus_tile(D):                          # control: the complement of one tile with the division of its boundary
    return D[1:], division(D[0], cells_of(D))

# ---------- (F1), (F2), (F3) and the pattern ----------
def faces_from_2faces(F2):
    d = {f: 2 for f in F2}
    for f, g in itertools.combinations(F2, 2):
        c = f & g
        if len(c) == 2: d[c] = 1
        elif len(c) > 2: raise ValueError('not a polytope')
    for v in set().union(*F2): d[fs([v])] = 0
    assert sum((-1)**k for k in d.values()) == 2
    return d

def connected(S):
    S = list(S)
    if not S: return False
    seen = {0}; st = [0]
    while st:
        i = st.pop()
        for j in range(len(S)):
            if j not in seen and S[i] & S[j]: seen.add(j); st.append(j)
    return len(seen) == len(S)

def analyse(C, R, tile2):
    faces = {t: faces_from_2faces(tile2[t]) for t in C}
    dim = {}
    for t in C:
        for c, k in faces[t].items(): assert dim.setdefault(c, k) == k
    cnt = collections.Counter(c for t in C for c in faces[t])
    bad = collections.Counter()
    bd = {c for c in dim if dim[c] == 2 and cnt[c] == 1}
    if bd != set(R) or any(cnt[c] > 2 for c in dim if dim[c] == 2): bad['boundary'] += 1
    if sum((-1)**k for k in dim.values()) - len(C) != 1: bad['Euler characteristic'] += 1
    Rc = [{c for f in R if R[f] == i for c in dim if c <= f} for i in range(4)]
    I = {J: set.intersection(*[Rc[j] for j in J]) for k in range(1, 5) for J in itertools.combinations(range(4), k)}
    for J, S in I.items():                           # discs, arcs, points, nothing
        ch = sum((-1)**dim[c] for c in S)
        if len(J) == 4: good = not S
        elif len(J) == 3: good = len(S) == 1 and all(dim[c] == 0 for c in S)
        elif len(J) == 2:
            deg = collections.Counter(v for c in S if dim[c] == 1 for v in c)
            good = ch == 1 and connected(S) and all(dim[c] < 2 for c in S) and max(deg.values(), default=0) <= 2 and len(S) > 1
        else:
            ed = collections.Counter(e for f in S if dim[f] == 2 for e in S if dim[e] == 1 and e < f)
            b = [e for e in S if dim[e] == 1 and ed[e] == 1]; dv = collections.Counter(v for e in b for v in e)
            good = ch == 1 and connected(S) and set(ed.values()) <= {1, 2} and connected(set(b)) and set(dv.values()) == {2} \
                   and all(any(c <= f for f in S if dim[f] == 2) for c in S)
        if not good: bad['pattern'] += 1
    single = lambda S: (not S) or sum(1 for c in S if all(d <= c for d in S)) == 1
    for t in C:
        for J, S in I.items():
            if not single({c for c in faces[t] if c in S}): bad['F2'] += 1
    for J, S in I.items():
        L = list(S)
        for a, b in itertools.combinations(L, 2):
            if a & b and not (single({c for c in L if c <= a and c <= b}) and (a & b) in S): bad['F3'] += 1
    for t, u in itertools.combinations(C, 2):
        if t & u and not (single({c for c in faces[t] if c in faces[u]}) and (t & u) in faces[t]): bad['F1'] += 1
    return bad, dict(faces=faces, dim=dim, Rc=Rc)

# ---------- the manifolds ----------
def bundle(n): return [tuple(sorted({(i+j) % n for j in range(5) if j != k})) for i in range(n) for k in (1, 2, 3)]
def check_manifold(K):
    """every triangle in two tetrahedra, every vertex link a 2-sphere; returns orientable, first Betti number mod 2"""
    st = collections.defaultdict(list)
    for t in K:
        for r in (1, 2, 3):
            for s in itertools.combinations(t, r): st[s].append(t)
    assert len(set(K)) == len(K) and all(len(st[s]) == 2 for s in st if len(s) == 3)
    for v in [s for s in st if len(s) == 1]:
        T = [fs(t) - fs(v) for t in st[v]]
        E = {fs(e) for t in T for e in itertools.combinations(t, 2)}; V = set().union(*T)
        assert len(V) - len(E) + len(T) == 2 and connected(set(T))
    sign = {K[0]: 1}; q = [K[0]]; ori = True
    while q:
        t = q.pop()
        for k in range(4):
            f = t[:k] + t[k+1:]
            u = next(x for x in st[f] if x != t); l = next(i for i in range(4) if u[i] not in f)
            s = -sign[t] * (-1)**(k+l)
            if u not in sign: sign[u] = s; q.append(u)
            elif sign[u] != s: ori = False
    assert len(sign) == len(K)
    V = [s for s in st if len(s) == 1]; E = [s for s in st if len(s) == 2]; T2 = [s for s in st if len(s) == 3]
    ei = {e: i for i, e in enumerate(E)}; piv = {}
    for f in T2:
        r = sum(1 << ei[e] for e in itertools.combinations(f, 2))
        while r:
            h = r.bit_length()
            if h in piv: r ^= piv[h]
            else: piv[h] = r; break
    return ori, len(E) - (len(V) - 1) - len(piv)

def fill(K, C, info):
    faces, dim, Rc = info['faces'], info['dim'], info['Rc']
    col = {c: tuple(i for i in range(4) if c in Rc[i]) for c in dim}
    size = {}                                    # cell -> number of its faces
    for t in C:
        for c in faces[t]:
            if c not in size: size[c] = sum(1 for d in faces[t] if d <= c)
    ids = {}; csize = []; cdim = []; names = []; tiles = []
    simplices = [tuple(tuple(sorted(p[:k])) for k in range(1, 5)) for t in K for p in itertools.permutations(t)]
    assert len(set(simplices)) == 24 * len(K)    # the barycentric subdivision, corners coloured by dimension
    for s in simplices:
        loc = {}
        for c in dim:
            name = (c, tuple(s[i] for i in range(4) if i not in col[c]))   # the cell and the smallest face of s that carries it
            if name not in ids: ids[name] = len(csize); csize.append(size[c]); cdim.append(dim[c]); names.append(name)
            loc[c] = ids[name]
        for t in C: tiles.append(tuple(loc[c] for c in faces[t]))
    at = [[] for _ in csize]
    for n, t in enumerate(tiles):
        for c in t: at[c].append(n)
    pairs = badp = 0                             # two tiles meet in one face if their common cells are the faces of the largest one
    for n, t in enumerate(tiles):
        cn = collections.Counter(); big = {}
        for c in t:
            z = csize[c]
            for m in at[c]:
                if m > n:
                    cn[m] += 1
                    if big.get(m, 0) < z: big[m] = z
        pairs += len(cn); badp += sum(1 for m in cn if cn[m] != big[m])
    chi = collections.Counter()                  # links: edges - 2-faces + tiles at v
    for i, (c, fc) in enumerate(names):
        if cdim[i] in (1, 2):
            pos = {j: k for k, j in enumerate(j for j in range(4) if j not in col[c])}
            for v in c:
                w = fs([v])
                chi[ids[(w, tuple(fc[pos[j]] for j in range(4) if j not in col[w]))]] += 1 if cdim[i] == 1 else -1
    t2 = [[c for c in t if cdim[c] == 2] for t in tiles]
    def one_piece(c):                            # the tiles at cell c are connected through 2-faces
        A = set(at[c]); st = [at[c][0]]; seen = set(st)
        while st:
            for f in t2[st.pop()]:
                for m in at[f]:
                    if m in A and m not in seen: seen.add(m); st.append(m)
        return len(seen) == len(A)
    linkbad = sum(1 for i in range(len(csize)) if cdim[i] == 0 and (chi[i] + len(at[i]) != 2 or not one_piece(i))
                  or cdim[i] == 1 and not one_piece(i))
    print('   tiles', len(tiles), '/ pairs that meet', pairs, 'bad pairs', badp, '/ every 2-face in two tiles',
          all(len(at[c]) == 2 for c in range(len(csize)) if cdim[c] == 2), '/ least number of tiles at an edge',
          min(len(at[c]) for c in range(len(csize)) if cdim[c] == 1), '/ bad edges or links', linkbad)

CASES = {'cube': (cell8, block), 'octahedron': (cell24, block), 'dodecahedron': (cell120, block), 'square_pyramid': (cube_bipyramid, block),
         'triangular_prism': (lambda: duoprism(3), block), 'pentagonal_prism': (lambda: duoprism(5), block),
         'cube_simple_vertex': (cell8, block_simple_vertex), 'dodecahedron_simple_vertex': (cell120, block_simple_vertex),
         'cube_minus_tile': (cell8, minus_tile), 'square_pyramid_minus_tile': (cube_bipyramid, minus_tile)}

for arg in sys.argv[1:]:
    case, _, n = arg.partition(':')
    gen, kind = CASES[case]; D = gen(); C, R = kind(D)
    pool = set(R) | {c for a, b in itertools.combinations(C, 2) for c in [a & b] if len(c) >= 3}
    bad, info = analyse(C, R, {t: [f for f in pool if f < t] for t in C})
    print(case, '/ tiles of the 3-sphere', len(D), '/ tiles of the block', len(C), '/ 2-faces in the four discs',
          [sum(1 for f in R if R[f] == i) for i in range(4)], '/ violations of (F1), (F2), (F3) and the pattern:', dict(bad) or 'none', flush=True)
    if n:
        K = bundle(int(n)); ori, b1 = check_manifold(K)
        print('   bundle over the circle,', n, 'vertices,', len(K), 'tetrahedra, orientable', ori, 'first Betti number mod 2:', b1)
        fill(K, C, info)
