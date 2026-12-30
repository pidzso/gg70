# The 600-cell from coordinates, exact in Q(sqrt 5): facts (F1), (F2), (F3), Lemma 4.1, the circuits in the box case of Theorem 6.2,
# Proposition 3.1 with a control, the 15 subgroups of Lemma 8.1, the table in the proof of Lemma 8.4, the small subgraphs of Section 7.
import itertools, sys
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import networkx as nx
import table_first as t
P, ip = t.cell600(); N = 120; A = [set(j for j in range(N) if ip(P[i], P[j]) == (0, 2)) for i in range(N)]
G = nx.Graph((i, j) for i in range(N) for j in A[i])
C = [frozenset(c) for c in nx.find_cliques(G)]; print('F1: maximal cliques', len(C), 'by size', dict(Counter(map(len, C))))
tr = Counter(frozenset(x) for c in C for x in itertools.combinations(c, 3)); print('  triangles', len(tr), 'each in', set(tr.values()), '4-cliques')
ico = nx.icosahedral_graph(); print('F2: neighbours of a cell form the icosahedron graph, common neighbours of adjacent cells a 5-circuit:', all(nx.is_isomorphic(G.subgraph(A[i]), ico) for i in range(N)), all(nx.is_isomorphic(G.subgraph(A[i] & A[j]), nx.cycle_graph(5)) for i, j in G.edges))
print('  icosahedron connectivity', nx.node_connectivity(ico), '; pairs that are not adjacent by (number of common neighbours, two and adjacent)', dict(Counter((len(c), len(c) == 2 and ico.has_edge(*c)) for u, v in nx.non_edges(ico) for c in [list(set(ico[u]) & set(ico[v]))])))
# symmetries: a map is fixed by the image of one 4-clique; extend by adjacency (each cell opposite a triangle)
opp = defaultdict(list)
for c in C:
    for x in c: opp[c - {x}].append(x)
def extend(src, dst):
    m = dict(zip(src, dst)); q = [tuple(src)]; seen = {frozenset(src)}
    while q:
        c = q.pop()
        for x in c:
            f = frozenset(c) - {x}; y = next(z for z in opp[f] if z != x); fi = frozenset(m[z] for z in f); o = opp.get(fi)
            if not o or m[x] not in o: return None
            yi = next(z for z in o if z != m[x])
            if m.setdefault(y, yi) != yi: return None
            nc = frozenset(f | {y})
            if nc not in seen: seen.add(nc); q.append(tuple(nc))
    return m
base = tuple(sorted(C[0])); st = [extend(base, p) for p in itertools.permutations(base)]; assert all(m and len(set(m.values())) == 120 for m in st)
nbc = next(c for c in C if len(c & set(base)) == 3); mv = extend(base, tuple(x if x in nbc else next(iter(nbc - set(base))) for x in base)); assert mv and len(set(mv.values())) == 120
seen = {frozenset(base)}; q = list(seen)
while q:
    c = q.pop()
    for m in st + [mv]:
        d = frozenset(m[x] for x in c)
        if d not in seen: seen.add(d); q.append(d)
print('F3: 24 automorphisms fix the clique, orbit of the clique', len(seen), '-> order', 24*len(seen))
# stabiliser of an edge
m123 = base[:3]; ends = opp[frozenset(m123)]; D = []
for p in itertools.permutations(m123):
    for e in ends: D.append(extend(m123 + (ends[0],), p + (e,)))
assert all(D); B = set(m123) | set(ends); orb = {frozenset(d[c] for d in D) for c in range(N) if c not in B}
print('Lemma 4.1: order', len(D), 'orbits', len(orb), sorted(map(len, orb)), 'p+ p- adjacent', ends[1] in A[ends[0]])
six = [min(o) for o in orb if len(o) == 6]; typ = Counter()
for c in six:
    s = [d for d in D if d[c] == c and any(d[x] != x for x in B)]; assert len(s) == 1; typ[(sum(s[0][x] == x for x in m123), sum(s[0][x] == x for x in ends))] += 1
print('  stabilisers in orbits of size 6: (fixed m, fixed p)', dict(typ), '(1,2) and (3,0) are the reflections')
print('Theorem 6.2, box: circuits abcd in the neighbours of a cell p that have another common neighbour q:', sum(1 for i in [0] for a, b, c, d in itertools.permutations(A[i], 4) if b in A[a] and c in A[b] and d in A[c] and a in A[d] for q in (A[a] & A[b] & A[c] & A[d]) - {i}))
# Q(sqrt5): (a, b) = a + b phi, rationals
mul = t.mul; add = lambda x, y: (x[0]+y[0], x[1]+y[1]); neg = lambda x: (-x[0], -x[1])
def inv(x): n = x[0]*x[0] + x[0]*x[1] - x[1]*x[1]; return (Fr(x[0]+x[1])/n, Fr(-x[1])/n)
x0 = base; pts = {}
def vert(c): return tuple(map(lambda k: (sum(P[i][k][0] for i in c), sum(P[i][k][1] for i in c)), range(4)))  # sum of the four cells, proportional to the vertex
h = ip(P[x0[0]], vert(x0)); assert all(ip(P[i], vert(x0)) == h for i in x0)
for c in C:
    if c == frozenset(x0): continue
    v = vert(c); bc = [add(h, neg(ip(P[i], v))) for i in x0]; s = bc[0]
    for z in bc[1:]: s = add(s, z)
    si = inv(s); pts[c] = [mul(z, si) for z in bc]
cells = [i for i in range(N) if i not in x0]; vof = {i: [c for c in C if i in c] for i in cells}
CH = {'cubical chamber': [(0,0,0),(1,0,0),(1,1,0),(1,1,1)], 'chamber of type A3': [(0,0,0),(2,0,0),(1,1,1),(1,1,-1)], 'regular tetrahedron': [(0,0,0),(1,1,0),(1,0,1),(0,1,1)], 'control, tetrahedron without symmetries': [(0,0,0),(7,0,0),(1,5,0),(2,1,6)]}
S4 = [extend(x0, p) for p in itertools.permutations(x0)]
for name, T in CH.items():
    E = {(i, j): sum((a-b)**2 for a, b in zip(T[i], T[j])) for i in range(4) for j in range(i)}
    def d2(u, v):   # -sum E_ij du_i du_j
        w = [add(a, neg(b)) for a, b in zip(u, v)]; s = (0, 0)
        for (i, j), e in E.items(): z = mul(w[i], w[j]); s = (s[0]-e*z[0], s[1]-e*z[1])
        return s
    cls = Counter(tuple(sorted(d2(pts[a], pts[b]) for a, b in itertools.combinations(vof[i], 2))) for i in cells)
    sy = [m for m, p in zip(S4, itertools.permutations(range(4))) if all(E[(max(p[i], p[j]), min(p[i], p[j]))] == E[(i, j)] for i, j in E)]
    print('Proposition 3.1', name, ': different lists of squared distances', len(cls), 'symmetries', len(sy), 'orbits', len({frozenset(m[i] for m in sy) for i in cells}))
# subgroups of the icosahedral group acting on the 12 neighbours of a cell (order 120)
c0 = 0; nbr = sorted(A[c0]); f0 = tuple(next(c for c in C if c0 in c)); f0 = (c0,) + tuple(x for x in f0 if x != c0)
H = []
for c in C:
    if c0 in c:
        for p in itertools.permutations([x for x in c if x != c0]):
            m = extend(f0, (c0,) + p); H.append(tuple(nbr.index(m[x]) for x in nbr))
H = sorted(set(H)); print('symmetries of a cell', len(H)); idx = {h: i for i, h in enumerate(H)}; mu = [[idx[tuple(a[b[i]] for i in range(12))] for b in H] for a in H]; e = idx[tuple(range(12))]
order = lambda i: next(k for k in range(1, 11) if pw(i, k) == e)
def pw(i, k):
    r = e
    for _ in range(k): r = mu[r][i]
    return r
good = [i for i in range(120) if order(i) not in (5, 10)]
def gen(S):
    S = set(S) | {e}; new = set(S)
    while new: new = {mu[a][b] for a in S for b in S} - S; S |= new
    return frozenset(S)
sub = {gen([i]) for i in good}; fr = set(sub)
while fr:
    nx_ = {gen(s | {i}) for s in fr for i in good if i not in s} if len(fr) < 4000 else set(); nx_ = {s for s in nx_ if all(order(i) not in (5, 10) for i in s)} - sub; sub |= nx_; fr = nx_
inve = [next(j for j in range(120) if mu[i][j] == e) for i in range(120)]; conj = {min(tuple(sorted(mu[mu[x][s]][inve[x]] for s in g)) for x in range(120)) for g in sub}
print('Lemma 8.1: subgroups without elements of order 5, 10 up to conjugacy', len(conj), sorted(map(len, conj), reverse=True))
nxs = nx.Graph((i, j) for i in range(12) for j in range(12) if nbr[j] in A[nbr[i]]); trg = [frozenset(x) for x in itertools.combinations(range(12), 3) if all(nxs.has_edge(a, b) for a, b in itertools.combinations(x, 2))]; assert len(trg) == 20
fx = lambda i: (sum(H[i][k] == k for k in range(12)), sum(frozenset(H[i][k] for k in x) == x for x in trg)); refl = [i for i in range(120) if order(i) == 2 and fx(i)[0] == 4]
rg = {gen(s) for r in range(4) for s in itertools.combinations(refl, r)}; res = {}
for g in rg:
    if any(order(i) in (5, 10) for i in g): continue
    rk = {1: 0, 2: 1, 4: 2, 8: 3, 6: 2}[len(g)]; res[len(g)] = tuple('%d+%d' % (sum(fx(i)[k] for i in g)//len(g), rk) for k in (0, 1))
print('Lemma 8.4: number of walls by the order of S_ref, (dodecahedron, icosahedron)', dict(sorted(res.items())))
dg = nx.dodecahedral_graph(); AA = [sum(1 << w for w in dg[v]) for v in range(20)]; r = Counter()
for n in range(3, 9):
    for I in itertools.combinations(range(20), n):
        m = sum(1 << v for v in I)
        if all(bin(AA[v] & m).count('1') >= 2 for v in I): r[(n, dg.subgraph(I).number_of_edges())] += 1
print('Section 7: sets of at most 8 vertices of the dodecahedron graph with all degrees at least 2, by (vertices, edges):', dict(r))
