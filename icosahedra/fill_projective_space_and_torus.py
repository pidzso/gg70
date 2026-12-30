# fill_projective_space_and_torus.py JOB    blocks of tiles (Definition 6.1) and strict decompositions of two manifolds
#
#   F2       condition (F2) and the pattern of the discs for the block of Proposition 6.6, for the choices of r_0, r_1 and P in Lemma 6.4
#   RP3, T3  the projective space (boundary of the 4-cube modulo -1) or the 3-torus (4 x 4 x 4 grid), subdivided barycentrically and
#            filled with the block (Lemma 6.2); every pair of tiles that meet is tested for meeting in one common face
#   control  the same tests for divisions that violate (F2)
# All data are finite sets of integers and names; there is no floating point.
import sys, itertools
from collections import defaultdict, deque, Counter
import networkx as nx

# ---------- polytopal spheres as lists of facets (vertex sets) ----------
def faces_of(tiles):
    """for every tile the list of (vertexset, dim) of its proper faces, from intersections of tiles"""
    out = []
    for t in tiles:
        S = {t & u for u in tiles if u != t and t & u}
        new = set(S)
        while new:
            add = set()
            for a in new:
                for b in S:
                    c = a & b
                    if c and c not in S and c not in add:
                        add.add(c)
            S |= add
            new = add
        dim = {}
        for c in sorted(S, key=len):
            sub = [dim[e] for e in dim if e < c]
            dim[c] = 1 + max(sub) if sub else 0
        assert all(len(c) == 1 for c in S if dim[c] == 0)
        out.append(dim)
    return out

def bipyramid(P3):
    return [frozenset(f) | {a} for f in P3 for a in ('N', 'S')]

def cube_faces():
    V = list(itertools.product((0, 1), repeat=3))
    return [frozenset(v for v in V if v[i] == e) for i in range(3) for e in (0, 1)]

def dodeca_faces():
    G = nx.icosahedral_graph()
    tri = [frozenset(c) for c in nx.enumerate_all_cliques(G) if len(c) == 3]
    return [frozenset(t for t in tri if v in t) for v in G]

def bitrunc5():
    V = set(itertools.permutations((0, 0, 1, 2, 2)))
    return [frozenset(v for v in V if v[i] == e) for i in range(5) for e in (0, 2)]

def simplexbd(n):
    V = range(n + 1)
    return [frozenset(set(V) - {i}) for i in V]

def duoprism(m, n):
    return [frozenset((i % m, j) for i in (a, a + 1) for j in range(n)) for a in range(m)] + \
           [frozenset((i, j % n) for i in range(m) for j in (b, b + 1)) for b in range(n)]

# ---------- the block of Proposition 6.6 ----------
def build_star(D):
    """returns (t0 faces, tiles of C as dict cell->dim, pstar dict p -> dict cell->dim)"""
    F = faces_of(D)
    t0, f0 = D[0], F[0]
    ps = [c for c in f0 if f0[c] == 2]
    nb = {}
    for p in ps:
        q = [j for j in range(1, len(D)) if D[j] & t0 == p]
        assert len(q) == 1
        nb[p] = q[0]
    assert len(set(nb.values())) == len(ps)
    C, pstar = [], {}
    for j in range(1, len(D)):
        if j not in nb.values():
            C.append(dict(F[j]))
    for k, p in enumerate(ps):
        j = nb[p]
        T = D[j]
        ren = lambda c: frozenset(v if v in T else (k, v) for v in c)
        for i in range(len(D)):
            if i == j:
                continue
            tile = {ren(c): d for c, d in F[i].items()}
            if i == 0:                 # this is T_p: its face p is T n t0
                assert p in tile
                pstar[p] = {}
                for c in tile:
                    if tile[c] == 2 and c != p:
                        for e in tile:
                            if e <= c:
                                pstar[p][e] = tile[e]
            else:
                C.append(tile)
    f = len(ps)
    assert len(C) == len(D) - 1 - f + f * (len(D) - 2)
    return f0, C, pstar

def divisions(f0, limit=None):
    """Lemma 6.4: all r_0 = F, r_1 = H with a common edge and all shortest paths P; yields four sets of 2-faces and P"""
    ps = [c for c in f0 if f0[c] == 2]
    edges = [c for c in f0 if f0[c] == 1]
    verts = [next(iter(c)) for c in f0 if f0[c] == 0]
    G = nx.Graph([tuple(e) for e in edges])
    n = 0
    for F, H in itertools.permutations(ps, 2):
        bc = F & H
        if len(bc) != 2:
            continue
        g = G.copy(); g.remove_nodes_from(bc)
        A, B = set(F) - bc, set(H) - bc
        best, paths = None, []
        for a in A:
            for d in B:
                L = nx.shortest_path_length(g, a, d)
                if best is None or L < best:
                    best, paths = L, []
                if L == best:
                    paths += list(nx.all_shortest_paths(g, a, d))
        for P in paths:
            wall = set()
            for c in (F, H):
                wall |= {e for e in edges if e <= c}
            wall |= {frozenset(e) for e in zip(P, P[1:])}
            dual = nx.Graph()
            dual.add_nodes_from(p for p in ps if p not in (F, H))
            for e in edges:
                if e not in wall:
                    x = [p for p in ps if e <= p]
                    dual.add_edge(*x)
            comp = list(nx.connected_components(dual))
            assert len(comp) == 2, comp
            yield [{F}, {H}, set(comp[0]), set(comp[1])], P
            n += 1
            if limit and n >= limit:
                return

# ---------- condition (F2), pattern ----------
def check_F(C, R, d):
    """C tiles (dict cell->dim), R list of d+1 dicts cell->dim. returns the number of violations of (F2) and whether the pattern holds"""
    bad = 0
    allR = {}
    for r in R:
        allR.update(r)
    RI = {}
    for m in range(1, d + 2):
        for I in itertools.combinations(range(d + 1), m):
            s = set(R[I[0]])
            for i in I[1:]:
                s &= set(R[i])
            RI[I] = s
    ok = True
    for I, s in RI.items():
        want = d - len(I)
        if want < 0:
            ok &= not s
        else:
            ok &= bool(s) and max(allR[c] for c in s) == want
            chi = sum((-1) ** allR[c] for c in s)
            ok &= chi == 1
            if want == 1:            # arc
                g = nx.Graph([tuple(c) for c in s if allR[c] == 1])
                ok &= nx.is_connected(g) and sorted(dict(g.degree()).values())[:2] == [1, 1] and max(dict(g.degree()).values()) <= 2
    for t in C:
        for I, s in RI.items():
            k = [c for c in t if c in s]
            if k:
                top = max(k, key=len)
                if not all(c <= top for c in k):
                    bad += 1
    return bad, ok

# ---------- manifolds: barycentric subdivisions of regular cell complexes, colour = dimension ----------
def flags(cells, dim, below, d):
    res = []
    def rec(ch):
        k = dim(ch[0])
        if k == 0:
            res.append(tuple(ch)); return
        for b in below(ch[0]):
            if dim(b) == k - 1:
                rec([b] + ch)
    for c in cells:
        if dim(c) == d:
            rec([c])
    assert len(set(res)) == len(res)
    return res

def rp(d):
    """boundary of the (d+1)-cube modulo the antipodal map"""
    sw = {0: 1, 1: 0, 2: 2}
    can = lambda c: min(c, tuple(sw[a] for a in c))
    cells = {can(c) for c in itertools.product((0, 1, 2), repeat=d + 1) if 2 * (d + 1) != sum(2 for a in c if a == 2)}
    dim = lambda c: sum(a == 2 for a in c)
    below = lambda c: {can(c[:i] + (e,) + c[i + 1:]) for i in range(d + 1) if c[i] == 2 for e in (0, 1)}
    return flags(cells, dim, below, d)

def torus(d, n):
    m = 2 * n
    cells = list(itertools.product(range(m), repeat=d))
    dim = lambda c: sum(a % 2 for a in c)
    below = lambda c: {c[:i] + ((c[i] + e) % m,) + c[i + 1:] for i in range(d) if c[i] % 2 for e in (1, -1)}
    return flags(cells, dim, below, d)

def is_simplicial(K):
    """two simplices with the same vertex set are equal, colours proper"""
    return len({frozenset(s) for s in K}) == len(K) and all(len(set(s)) == len(s) for s in K)

# ---------- fill and check all pairs ----------
def fill_check(K, C, R, d, links=True):
    """Lemma 6.2; two tiles meet in one face if their common cells are the faces of the largest one"""
    I = {}
    for i, r in enumerate(R):
        for c in r:
            I.setdefault(c, set()).add(i)
    ids, dims, nsub = {}, [], []
    tiles = []
    local = []
    for t in C:
        cs = sorted(t, key=lambda c: -t[c])
        local.append([(c, t[c], tuple(j for j in range(d + 1) if j not in I.get(c, ())), sum(1 for e in cs if e <= c)) for c in cs])
    for s in K:
        for loc in local:
            row = []
            for c, k, J, m in loc:
                name = (tuple(s[j] if j in J else None for j in range(d + 1)), c)
                q = ids.get(name)
                if q is None:
                    q = ids[name] = len(ids); dims.append(k); nsub.append(m)
                row.append(q)
            assert len(set(row)) == len(row)
            tiles.append(row)
    at = [[] for _ in ids]
    for n, row in enumerate(tiles):
        for q in row:
            at[q].append(n)
    pairs = bad = 0
    for n, row in enumerate(tiles):
        cnt, top = {}, {}
        for q in row:                      # highest dimension first
            for u in at[q]:
                if u > n:
                    if u in cnt:
                        cnt[u] += 1
                    else:
                        cnt[u] = 1; top[u] = q
        pairs += len(cnt)
        bad += sum(1 for u in cnt if cnt[u] != nsub[top[u]])
    deg = Counter(len(at[q]) for q in range(len(at)) if dims[q] == d - 1)
    deg2 = Counter(len(at[q]) for q in range(len(at)) if dims[q] == d - 2)
    fv = Counter(dims); chi = sum((-1) ** k * v for k, v in fv.items()) + (-1) ** d * len(tiles)
    badlink = 0
    if links and d == 3:
        L = defaultdict(lambda: [set(), set(), 0]); con = defaultdict(nx.Graph)
        vs = [[q for q in row if dims[q] == 0] for row in tiles]
        subs = {}
        for n, row in enumerate(tiles):
            loc = local[n % len(local)]
            for a, (c, k, J, m) in enumerate(loc):
                if k == 0:
                    v = row[a]
                    es = [row[b] for b, (e, ke, _, _) in enumerate(loc) if ke == 1 and c <= e]
                    fs = [row[b] for b, (e, ke, _, _) in enumerate(loc) if ke == 2 and c <= e]
                    x = L[v]; x[0].update(es); x[1].update(fs); x[2] += 1
                    for f in fs:
                        con[v].add_edge(('t', n), f)
        for v, x in L.items():
            if len(x[0]) - len(x[1]) + x[2] != 2 or not nx.is_connected(con[v]):
                badlink += 1
    print("   tiles", len(tiles), "/ pairs that meet", pairs, "bad pairs", bad, "/ every 2-face in two tiles", set(deg) == {2},
          "/ least number of tiles at an edge", min(deg2), "/ Euler characteristic", chi, "/ bad vertex links", badlink if links else "not tested", flush=True)

SPH = {'tetrahedron': lambda: simplexbd(4), 'square_pyramid': lambda: bipyramid(cube_faces()), 'pentagonal_pyramid': lambda: bipyramid(dodeca_faces()),
       'truncated_tetrahedron': bitrunc5, 'triangular_prism': lambda: duoprism(3, 3), 'heptagonal_prism': lambda: duoprism(7, 7)}

def job_F2():
    for name in SPH:
        D = SPH[name]()
        f0, C, ps = build_star(D)
        n = bad = 0; lens = Counter()
        cap = 60 if len(C) > 100 else None
        for r, P in divisions(f0, cap):
            R = []
            for x in r:
                u = {}
                for p in x:
                    u.update(ps[p])
                R.append(u)
            b, ok = check_F(C, R, 3)
            n += 1; bad += (b > 0) or (not ok); lens[len(P) - 1] += 1
        print(name, "/ tiles of the 3-sphere", len(D), "/ tiles of the block", len(C), "/ divisions", n, "/ edges of P: number", dict(sorted(lens.items())), "/ failing", bad, flush=True)

def Rg(ps, r):
    R = []
    for x in r:
        u = {}
        for p in x:
            u.update(ps[p])
        R.append(u)
    return R

def job_M(names, man):
    K = {'RP3': lambda: rp(3), 'T3': lambda: torus(3, 2)}[man]()
    print({"RP3": "projective space", "T3": "3-torus"}[man], "/ tetrahedra", len(K), "/ simplicial complex", is_simplicial(K))
    for name in names:
        f0, C, ps = build_star(SPH[name]())
        divs = list(divisions(f0, 400))
        r, P = max(divs, key=lambda x: (len(x[1]), min(map(len, x[0]))))
        print(name, "/ tiles of the block", len(C), "/ 2-faces of r_0 to r_3", [len(x) for x in r], "/ edges of P", len(P) - 1, flush=True)
        fill_check(K, C, Rg(ps, r), 3)

def job_control():
    """(1) the complement of one tile, truncated tetrahedron and pentagonal pyramid, with the best division of Lemma 6.4
       (2) the block of Proposition 6.6 with a path P that is not a shortest one: two of its vertices are joined by another edge"""
    K = rp(3)
    for name in ('truncated_tetrahedron', 'pentagonal_pyramid'):
        D = SPH[name](); F = faces_of(D); f0 = F[0]
        C = [dict(x) for x in F[1:]]
        best = None
        for r, P in divisions(f0, 200):
            R = [{e: f0[e] for p in x for e in f0 if e <= p} for x in r]
            b, ok = check_F(C, R, 3)
            if best is None or b < best[0]:
                best = (b, R)
        print("complement of one tile", name, "/ least number of violations of (F2) over the divisions:", best[0])
        fill_check(K, C, best[1], 3)
    n = v = 0
    f1, C1, p1 = build_star(SPH['truncated_tetrahedron']())
    fac = list(p1); G = nx.Graph([tuple(e) for e in f1 if f1[e] == 1])
    for F, H in itertools.permutations(fac, 2):
        if len(F & H) != 2: continue
        g = G.copy(); g.remove_nodes_from(F & H)
        for a in set(F) - (F & H):
            for d in set(H) - (F & H):
                h = g.copy(); h.remove_nodes_from((set(F) | set(H)) - {a, d})
                if not (h.has_node(a) and h.has_node(d)): continue
                for P in nx.all_simple_paths(h, a, d, cutoff=9):
                    if g.subgraph(P).number_of_edges() == len(P) - 1: continue
                    edges = [e for e in f1 if f1[e] == 1]
                    wall = {e for e in edges if e <= F or e <= H} | {frozenset(e) for e in zip(P, P[1:])}
                    dual = nx.Graph(); dual.add_nodes_from(p for p in fac if p not in (F, H))
                    for e in edges:
                        if e not in wall: dual.add_edge(*[p for p in fac if e <= p])
                    comp = list(nx.connected_components(dual))
                    if len(comp) != 2: continue
                    b, ok = check_F(C1, Rg(p1, [{F}, {H}, comp[0], comp[1]]), 3)
                    n += 1; v += b > 0
                    if n == 1:
                        print("truncated_tetrahedron, first path P that is not shortest / violations of (F2)", b)
                        fill_check(K, C1, Rg(p1, [{F}, {H}, comp[0], comp[1]]), 3, links=False)
                    if n >= 40:
                        print("paths P that are not shortest:", n, "divisions,", v, "violate (F2)"); return

job = sys.argv[1]
if job == 'F2': job_F2()
elif job == 'RP3': job_M(['tetrahedron', 'square_pyramid', 'pentagonal_pyramid', 'truncated_tetrahedron', 'heptagonal_prism'], 'RP3')
elif job == 'T3': job_M(['truncated_tetrahedron', 'pentagonal_pyramid'], 'T3')
elif job == 'control': job_control()
