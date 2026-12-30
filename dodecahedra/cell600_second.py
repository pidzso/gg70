# Second construction of the 600-cell: the 115 cells that do not meet an edge, their orbits (Lemma 4.1), the orbits on the 116 cells that
# do not contain a vertex (Proposition 3.1), and the comparison with the tiles and walls of data/certificate15.json. Exact in Q(sqrt 5).
# usage: python cell600_second.py [control]    control: two edges ab, cd of the graph of the certificate are replaced by ad, cb
import itertools, json, os, sys
from fractions import Fraction as F
def _reject(t, e, tb): print('REJECTED:' if t is AssertionError else t.__name__ + ':', *e.args)
sys.excepthook = _reject
W = os.path.dirname(os.path.abspath(__file__))
# numbers a+b*sqrt5 as pairs; coordinates times 4 are integers
def mul(x, y): return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
Z = (0, 0); ONE = (4, 0); H = (2, 0); PH = (1, 1); PI = (-1, 1)   # 4*1, 4*1/2, 4*phi/2, 4*1/(2phi)
def neg(x): return (-x[0], -x[1])
P = []
for i in range(4):
    for s in (0, 1):
        v = [Z] * 4; v[i] = neg(ONE) if s else ONE; P.append(tuple(v))
for s in itertools.product((0, 1), repeat=4): P.append(tuple(neg(H) if t else H for t in s))
def even(p): return sum(p[i] > p[j] for i in range(4) for j in range(i + 1, 4)) % 2 == 0
for p in itertools.permutations(range(4)):
    if even(p):
        for s in itertools.product((0, 1), repeat=3):
            b = [neg(x) if t else x for x, t in zip((PH, H, PI), s)] + [Z]
            P.append(tuple(b[p[i]] for i in range(4)))
assert len(set(P)) == 120
def ip(u, v):
    a = b = 0
    for x, y in zip(u, v):
        m = mul(x, y); a += m[0]; b += m[1]
    return (a, b)
assert all(ip(u, u) == (16, 0) for u in P)
A = [set(j for j in range(120) if ip(P[i], P[j]) == (4, 4)) for i in range(120)]   # inner product phi/2
assert all(len(a) == 12 for a in A)
tets = set()
for i in range(120):
    for j in A[i]:
        for k in A[i] & A[j]:
            for l in A[i] & A[j] & A[k]: tets.add(frozenset((i, j, k, l)))
assert len(tets) == 600
over = {}
for t in tets:
    for x in t: over.setdefault(t - {x}, []).append(x)
assert all(len(v) == 2 for v in over.values())
def extend(src, dst):
    m = dict(zip(src, dst)); todo = [tuple(src)]; seen = {frozenset(src)}
    while todo:
        t = todo.pop()
        for x in t:
            tri = frozenset(t) - {x}; y = [q for q in over[tri] if q != x][0]
            it = frozenset(m[q] for q in tri); iy = [q for q in over[it] if q != m[x]][0]
            if m.setdefault(y, iy) != iy: return None
            n = tri | {y}
            if n not in seen: seen.add(n); todo.append(tuple(n))
    if len(set(m.values())) != 120 or any((m[j] in A[m[i]]) is False for i in range(120) for j in A[i]): return None
    return m
def orbits(maps, cells):
    left = set(cells); out = []
    while left:
        c = min(left); o = {m[c] for m in maps}; out.append(sorted(o)); left -= o
    return out
def desc(m, cells): return sum(m[c] == c for c in cells)
t0 = tuple(sorted(next(iter(sorted(tets, key=sorted)))))
tri = t0[:3]; pp = over[frozenset(tri)]
maps = [extend(tri + (pp[0],), q + (e,)) for q in itertools.permutations(tri) for e in pp]
assert all(maps); print('stabiliser of the edge: order', len(maps))
B = set(tri) | set(pp); cells = [c for c in range(120) if c not in B]
O = orbits(maps, cells)
print('orbits on the', len(cells), 'cells:', len(O), 'sizes', sorted(len(o) for o in O))
# type of the stabiliser of a representative: permutations of the triangle and exchange of the ends
for o in O:
    st = []
    for m in maps:
        if m[o[0]] == o[0]:
            fixed = sum(m[x] == x for x in tri); st.append(('id' if fixed == 3 else 'swap' if fixed == 1 else 'rot') + ('' if m[pp[0]] == pp[0] else '*'))
    print('  size', len(o), 'stabiliser', sorted(st), 'linear invariants', end=' ')
    # dimension of the invariants of (l1,l2,l3,z) = mean of the traces
    tr = {'id': 3, 'swap': 1, 'rot': 0}
    print(F(sum(tr[s.strip('*')] + (-1 if '*' in s else 1) for s in st), len(st)))
bv = [t for t in tets if len(t & B) == 4]
print('vertices of the 120-cell whose four cells are all removed:', len(bv), '; others', 600 - len(bv))
# boundary of the ball: triangles in exactly one removed tetrahedron
bt = {}
for t in bv:
    for x in t: bt[t - {x}] = bt.get(t - {x}, 0) + 1
bd = [t for t, c in bt.items() if c == 1]
print('boundary triangles', len(bd), 'induced: triangles of the 600-cell inside B', sum(1 for t in over if t <= B), 'edges inside B', sum(len(A[x] & B) for x in B) // 2)
# 116 cells: subgroups of the S4 at a tetrahedron
def grp(perms): return [extend(t0, tuple(t0[i] for i in p)) for p in perms]
rest = [c for c in range(120) if c not in t0]
S4 = list(itertools.permutations(range(4)))
D4 = [p for p in S4 if {frozenset((p[0], p[2])), frozenset((p[1], p[3]))} == {frozenset((0, 2)), frozenset((1, 3))}]
half = [(0, 1, 2, 3), (3, 2, 1, 0)]
for n, g in (('half-turn', half), ('order 8', D4), ('order 24', S4)):
    m = grp(g); assert all(m); o = orbits(m, rest)
    b = F(sum(desc(x, rest) for x in m), len(m))
    print('116 cells,', n, len(m), ': orbits', len(o), 'by Burnside', b, 'fixed cells', sorted((desc(x, rest) for x in m), reverse=True))
# comparison with the certificate
import networkx as nx
d = json.load(open(os.path.join(W, 'data', 'certificate15.json')))
T = {}
for i, t in enumerate(d['tiles']):
    V = [tuple(F(x) for x in p) for p in t]
    for p in itertools.permutations(range(3)):
        for s in (1, -1): T[frozenset((v[p[0]], v[p[1]], v[p[2]], v[3] * s) for v in V)] = i
inc = {}
for n, k in enumerate(T):
    for v in k: inc.setdefault(v, set()).add(n)
for v, s in inc.items():
    for a in range(3):
        if v[a] == 0: s.add('w%d' % a)
    if v[3] == 1: s.add('t')
    if v[3] == -1: s.add('b')
G = nx.Graph()
for s in inc.values():
    assert len(s) == 4
    G.add_edges_from(itertools.combinations(s, 2))
for a, b in (('w0', 'w1'), ('w0', 'w2'), ('w1', 'w2')): G.add_edge(a, b)
if 'control' in sys.argv:
    a, b = 'w0', 'w1'; c, d = next((c, d) for c, d in G.edges if not {c, d} & {a, b} and not G.has_edge(a, d) and not G.has_edge(c, b))
    G.remove_edges_from([(a, b), (c, d)]); G.add_edges_from([(a, d), (c, b)]); print('control: two edges exchanged')
H6 = nx.Graph([(i, j) for i in range(120) for j in A[i] if i < j])
gm = nx.isomorphism.GraphMatcher(G, H6)
ok = nx.could_be_isomorphic(G, H6) and gm.is_isomorphic(); print('cells and walls of the certificate form the 600-cell graph:', ok, '; vertices', len(inc))
if ok:
    im = {gm.mapping[w] for w in ('w0', 'w1', 'w2', 't', 'b')}
    sets = {frozenset(gm.mapping[x] for x in s) for s in inc.values()}
    print('all four-sets are tetrahedra:', sets <= tets, len(sets), '; missing ones', sorted(sorted(t & im) == sorted(t) for t in tets - sets))
print('orbit numbers of the certificate, sizes', [list(T.values()).count(i) for i in range(20)])
