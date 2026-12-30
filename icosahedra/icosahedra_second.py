# icosahedra_second.py JOB    gluings of icosahedra (Section 8), checked from the data files alone, with integer arrays
#
#   sphere   Lemma 8.3: the gluing of 1158 icosahedra in data/sphere_1158.txt, and the sphere cut open at the face a
#   folds    Lemma 8.2: the folds of one icosahedron in data/folds.txt, made one after the other on the boundary sphere
#   fill     Theorem D for the boundary of the 4-simplex: 5 folded icosahedra, 25 copies of the 1158 icosahedra
#   control  two gluings of the sphere exchanged; one fold twisted; one lens left out in each tetrahedron; projective plane x circle
#
# A corner has the number 3(20 t + f) + i (corner i of face f of tile t). A gluing is an array G: corner -> corner of the other face,
# -1 at a free face. Classes of vertices and of directed edges are connected components of graphs.
import heapq, itertools, random, sys
import networkx as nx
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
FC = [t for i in range(5) for j in [(i+1) % 5] for t in ((10, i, j), (11, 5+j, 5+i), (j, i, 5+i), (j, 5+i, 5+j))]
EI = {}
for t in FC:
    for i in range(3):
        for a, b in ((t[i], t[(i+1) % 3]), (t[(i+1) % 3], t[i])): EI.setdefault((a, b), len(EI))
FCn = np.array(FC)
OE = np.array([[EI[t[i], t[(i+1) % 3]] for i in range(3)] for t in FC])   # directed edge from corner i to corner i+1
RE = np.array([[EI[t[(i+1) % 3], t[i]] for i in range(3)] for t in FC])
REV = np.zeros(60, int); SRC = np.zeros(60, int)
for (a, b), k in EI.items(): REV[k] = EI[b, a]; SRC[k] = a
def tile_ok():
    g = nx.Graph(list(EI))
    return len(set(map(frozenset, FC))) == 20 and nx.is_isomorphic(g, nx.icosahedral_graph()) \
        and all(sum(1 for t in FC if a in t and b in t) == 2 for a, b in EI)
def comp(n, a, b):
    return connected_components(coo_matrix((np.ones(len(a), dtype=np.int8), (a, b)), shape=(n, n)), directed=False)[1]

class Cx: pass
def analyse(G, C):
    G = np.asarray(G); n = 60*C; x = np.arange(n); fr = G < 0
    y = np.where(fr, x, G)
    assert (y[y] == x).all(), 'not an involution'
    ff = y.reshape(-1, 3)//3; assert (ff[:, 0] == ff[:, 1]).all() and (ff[:, 0] == ff[:, 2]).all(), 'faces torn'
    own = (ff[:, 0] == np.arange(20*C)); assert (own == fr.reshape(-1, 3)[:, 0]).all(), 'face glued to itself'
    tile = x//60; loc = x % 60//3; pos = x % 3
    vert = 12*tile+FCn[loc, pos]
    r = Cx(); r.vc = comp(12*C, vert, vert[y]); r.V = r.vc.max()+1
    yn = y[x-pos+(pos+1) % 3]                              # image of the next corner
    fwd = (yn % 3 == (y % 3+1) % 3)
    oe = 60*tile+OE[loc, pos]
    im = 60*(y//60)+np.where(fwd, OE[y % 60//3, y % 3], RE[yn % 60//3, yn % 3])
    rv = lambda k: 60*(k//60)+REV[k % 60]
    r.oc = comp(60*C, np.r_[oe, rv(oe)], np.r_[im, rv(im)])
    allo = np.arange(60*C); r.rev = int((r.oc == r.oc[rv(allo)]).sum())
    r.odeg = np.bincount(r.oc)                             # number of tile edges in each class of directed edges
    r.E = len(r.odeg)//2
    r.F = int(((~own).sum())//2+own.sum()); r.C = C; r.free = [int(f) for f in np.nonzero(own)[0]]
    r.connected = len(set(comp(C, np.arange(20*C)//20, ff[:, 0]//20))) == 1
    lf = np.bincount(r.vc, minlength=r.V); w = np.where(fr, 2, 1)       # links: faces, edges, vertices
    le = np.bincount(r.vc[vert], weights=w, minlength=r.V)/2
    r.st = np.zeros(len(r.odeg), int); r.st[r.oc[allo]] = r.vc[12*(allo//60)+SRC[allo % 60]]
    r.back = np.zeros(len(r.odeg), int); r.back[r.oc[allo]] = r.oc[rv(allo)]
    r.link = lf-le+np.bincount(r.st, minlength=r.V)
    r.hist = {int(a): int(b)//2 for a, b in zip(*np.unique(r.odeg, return_counts=True))}
    return r
def faceinfo(r, F):
    t, f = divmod(F, 20)
    return [int(r.vc[12*t+a]) for a in FC[f]], [int(r.odeg[r.oc[60*t+OE[f][i]]]) for i in range(3)]
def show(name, r):
    print(name+': tiles', r.C, 'vertices', r.V, 'edges', r.E, 'faces', r.F, '/ connected', r.connected, '/ edges identified with their reverse', r.rev,
          '/ free faces', len(r.free), '/ Euler characteristics of the links', sorted({int(x) if x == int(x) else float(x) for x in r.link}),
          '/ edges by degree', r.hist, flush=True)

def read_sphere():
    g = [int(x) for line in open('data/sphere_1158.txt') if not line.startswith('#') for x in line.split()]
    G = np.full(3*len(g), -1)
    for f, h in enumerate(g):                              # edge j of face q lies on edge 0 of face f, in the opposite direction
        q, j = divmod(h, 3)
        G[3*f] = 3*q+(j+1) % 3; G[3*f+1] = 3*q+j; G[3*f+2] = 3*q+(j+2) % 3
    return G, len(g)//20
def read_folds():
    rows = [line.split() for line in open('data/folds.txt') if not line.startswith('#')]
    num = lambda t: [set(x) for x in FC].index(set(t))
    pairs, free, lens = [], {}, []
    for kind, *x in rows:
        x = list(map(int, x))
        if kind == 'glue': pairs.append((num(x[:3]), num(x[3:]), list(zip(x[:3], x[3:]))))
        if kind == 'free': free[num(x[:3])] = dict(zip(x[:3], x[3:]))
        if kind == 'lens': lens.append(num(x))
    return pairs, free, lens
def glue(G, F, H, m):                                      # corner i of F -> corner m[i] of H
    for i in range(3): G[3*F+i] = 3*H+m[i]; G[3*H+m[i]] = 3*F+i

# ---------- fundamental group: generators = classes of edges, relators = faces and tree edges; Tietze eliminations ----------
def red(w):
    s = []
    for x in w:
        if s and s[-1] == -x: s.pop()
        else: s.append(x)
    i, j = 0, len(s)-1
    while i < j and s[i] == -s[j]: i += 1; j -= 1
    return tuple(s[i:j+1])
def group(G, r, seed=1):
    gid = {}; rep = {}
    for c in range(len(r.odeg)):
        if c not in gid: n = len(gid)//2+1; gid[c] = n; gid[int(r.back[c])] = -n; rep[n] = c
    n = len(rep); tree = nx.Graph()
    tree.add_edges_from((int(r.st[c]), int(r.st[r.back[c]]), {'g': g}) for g, c in rep.items() if r.st[c] != r.st[r.back[c]])
    rel = [(d['g'],) for _, _, d in nx.minimum_spanning_edges(tree, data=True)]
    for F in range(20*r.C):
        if G[3*F] < 0 or G[3*F]//3 > F:
            t, f = divmod(F, 20); rel.append(tuple(gid[int(r.oc[60*t+OE[f][i]])] for i in range(3)))
    rnd = random.Random(seed); R = {i: red(w) for i, w in enumerate(rel)}; occ = {g: set() for g in range(1, n+1)}
    for i, w in R.items():
        for x in w: occ[abs(x)].add(i)
    alive = set(occ); hp = [(len(w), rnd.random(), i) for i, w in R.items()]; heapq.heapify(hp)
    while hp:
        l, _, i = heapq.heappop(hp)
        if i not in R or len(R[i]) != l: continue
        w = R[i]
        if l == 0: del R[i]; continue
        cnt = {}
        for x in w: cnt[abs(x)] = cnt.get(abs(x), 0)+1
        c = [(sum(R[j].count(g)+R[j].count(-g) for j in occ[g]), g) for g in cnt if cnt[g] == 1]
        if not c or l > 400: continue
        g = min(c)[1]; p = [abs(x) for x in w].index(g)
        u = w[p+1:]+w[:p]                                  # g^e u = 1
        inv = tuple(-x for x in reversed(u))
        gv = inv if w[p] > 0 else u; gi = tuple(-x for x in reversed(gv))
        for j in list(occ[g]):
            old = R[j]
            for x in old: occ[abs(x)].discard(j)
            if j == i: continue
            z = []
            for x in old: z.extend(gv if x == g else gi if x == -g else (x,))
            R[j] = z = red(z)
            for x in z: occ[abs(x)].add(j)
            heapq.heappush(hp, (len(z), rnd.random(), j))
        del R[i]; alive.discard(g)
    return n, len(rel), len(alive), len(set(R.values()))

# ---------- the folds, one after the other, on the boundary sphere of the ball ----------
def folds(pairs):
    """the boundary sphere is given by half-edges (f, i) from corner i to corner i+1 of the triangle f. A step is legal if the two
    triangles have one common edge and different corners opposite to it, or exactly two common edges that end in one point; after
    every step the surface is tested to be a sphere"""
    he = {(FC[f][i], FC[f][(i+1) % 3]): (f, i) for f in range(20) for i in range(3)}
    tw = {(f, i): he[FC[f][(i+1) % 3], FC[f][i]] for f in range(20) for i in range(3)}
    V = {(f, i): FC[f][i] for f in range(20) for i in range(3)}; log = []
    for f, g, m in pairs:
        pos = {FC[f].index(a): FC[g].index(b) for a, b in m}
        if any((pos[i]-pos[(i+1) % 3]) % 3 != 1 for i in range(3)): return log, 'orientation'
        e = [(i, pos[(i+1) % 3]) for i in range(3)]        # edge i of f lies on edge e of g
        sh = [(i, j) for i, j in e if tw[f, i] == (g, j)]
        if len(sh) not in (1, 2): return log, 'no common edge in the right position'
        c = d = None
        if len(sh) == 1:
            i, j = sh[0]; c = V[f, (i+2) % 3]; d = V[g, (j+2) % 3]
            if c == d: return log, 'opposite corners are equal'
        for i, j in e:
            if (i, j) not in sh: x, y = tw[f, i], tw[g, j]; tw[x] = y; tw[y] = x
        for i in range(3): del tw[f, i], V[f, i], tw[g, i], V[g, i]
        for k in V:
            if V[k] == d: V[k] = c
        orb = 0; left = set(V)                             # vertices by turning round them, compared with the names
        while left:
            h = h0 = next(iter(left)); name = V[h]; orb += 1
            while True:
                left.discard(h); assert V[h] == name; h = tw[h[0], (h[1]+2) % 3]
                if h == h0: break
        assert orb == len(set(V.values())) and orb-len(V)//2+len(V)//3 == 2 and all(tw[tw[k]] == k for k in tw)
        log.append(len(sh))
    return log, 'all steps legal'

def build(tets, D, lab):
    """one folded tile for each tetrahedron, free faces with the same corners glued"""
    G = np.concatenate([np.where(D >= 0, D+60*t, -1) for t in range(len(tets))]); at = {}
    for t, x in enumerate(tets):
        for f in lab:
            cor = [x[lab[f][a]] for a in FC[f]]; at.setdefault(frozenset(cor), []).append((20*t+f, cor))
    for v in at.values(): (F, c), (H, d) = v; glue(G, F, H, [d.index(z) for z in c])
    return G, len(tets)
def fillface(G, C, Fs, P, PC, pa):
    """Lemma 8.4: P cut open at its face pa is inserted at the faces Fs"""
    pb = int(P[3*pa])//3; n = C; big = np.concatenate([G, np.full(60*PC*len(Fs), -1)])
    for F in Fs:
        H = int(big[3*F])//3; m = [int(big[3*F+i]) % 3 for i in range(3)]
        big[60*n:60*(n+PC)] = P+60*n
        A, B = 20*n+pa, 20*n+pb; pm = [int(P[3*pa+i]) % 3 for i in range(3)]
        glue(big, F, A, [0, 1, 2])
        for i in range(3): big[3*B+pm[i]] = 3*H+m[i]; big[3*H+m[i]] = 3*B+pm[i]
        n += PC
    return big, n
def folded():
    pairs, lab, lens = read_folds(); D = np.full(60, -1)
    for f, g, m in pairs: glue(D, f, g, [FC[g].index(dict(m)[a]) for a in FC[f]])
    return D, lab, lens, pairs
def face_a(P, PC):
    r = analyse(P, PC); return next(F for F in range(20*PC) if len(set(faceinfo(r, F)[0])) == 3)

job = sys.argv[1]
S4 = [tuple(j for j in range(5) if j != i) for i in range(5)]      # boundary of the 4-simplex
P, PC = read_sphere()
if job == 'sphere':
    print('tile is an icosahedron:', tile_ok(), '/ pairs of faces', len(P)//6)
    r = analyse(P, PC); show('sphere', r); a = face_a(P, PC); b = int(P[3*a])//3
    print('  face a = face', a % 20, 'of tile', a//20, '/ its corners and the degrees of its edges', *faceinfo(r, a))
    print('  fundamental group: %d generators, %d relators; after elimination %d generators, %d relators' % group(P, r))
    H = P.copy(); H[3*a:3*a+3] = -1; H[3*b:3*b+3] = -1
    q = analyse(H, PC); show('lens (cut open at a)', q)
    e = [sorted(int(q.oc[60*(F//20)+k]) for k in E[F % 20]) for F, E in ((a, OE), (b, RE))]
    print('  the two free triangles have the same three boundary edges:', e[0] == e[1])
elif job == 'folds':
    D, lab, lens, pairs = folded(); log, end = folds(pairs)
    print('common edges in the steps', log, '/', end)
    r = analyse(D, 1); show('folded icosahedron', r)
    outer = {int(r.oc[k]) for f in r.free for k in list(OE[f])+list(RE[f])}
    print('  free faces of the data file', sorted(lab) == r.free, '/ vertex of each corner of the tetrahedron',
          {c: sorted({int(r.vc[a]) for d in lab.values() for a in d if d[a] == c}) for c in range(4)})
    print('  faces with three different corners', sum(len(set(faceinfo(r, f)[0])) == 3 for f in range(20)),
          '/ degrees of the inner edges', sorted(int(r.odeg[c]) for c in range(len(r.odeg)) if c not in outer)[::2])
    on = [{int(c) for c in list(r.oc[OE[f]])+list(r.oc[RE[f]]) if r.odeg[c] < 3 and int(c) not in outer} for f in lens]
    print('  inner edges of degree less than 3 on each lens triangle', [len(x)//2 for x in on], '/ together', len(set.union(*on))//2,
          '/ lens triangles are different inner faces', len({min(f, int(D[3*f])//3) for f in lens if D[3*f] >= 0}) == len(lens))
elif job == 'fill':
    D, lab, lens, _ = folded(); G, C = build(S4, D, lab); show('5 folded icosahedra', analyse(G, C))
    B, n = fillface(G, C, [20*t+f for t in range(C) for f in lens], P, PC, face_a(P, PC)); show('25 lenses inserted', analyse(B, n))
elif job == 'control':
    K = P.copy(); F1, F2 = 0, 1000; M1, M2 = int(K[0])//3, int(K[3000])//3
    m1 = [int(K[i]) % 3 for i in range(3)]; m2 = [int(K[3000+i]) % 3 for i in range(3)]
    glue(K, F1, M2, m2); glue(K, F2, M1, m1); show('control, two gluings of the sphere exchanged', analyse(K, PC))
    D, lab, lens, pairs = folded(); q = pairs[0][2]
    log, end = folds([(pairs[0][0], pairs[0][1], [(q[0][0], q[1][1]), (q[1][0], q[2][1]), (q[2][0], q[0][1])])]+pairs[1:])
    print('control, first fold twisted: legal steps', len(log), 'of 8 /', end)
    G, C = build(S4, D, lab)
    B, n = fillface(G, C, [20*t+f for t in range(C) for f in lens[1:]], P, PC, face_a(P, PC)); show('control, one lens left out in each tetrahedron', analyse(B, n))
    RP = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5), (1, 2, 4), (2, 3, 5), (1, 3, 4), (2, 4, 5), (1, 3, 5)]   # projective plane
    T = []
    for t in RP:
        a, b, c = sorted(t)
        for i in range(4):
            j = (i+1) % 4
            T += [((a, i), (b, i), (c, i), (c, j)), ((a, i), (b, i), (b, j), (c, j)), ((a, i), (a, j), (b, j), (c, j))]
    G, C = build(T, D, lab); r = analyse(G, C); show('control, projective plane x circle from 120 folded icosahedra', r)
    print('  fundamental group: %d generators, %d relators; after elimination %d generators, %d relators' % group(G, r))
