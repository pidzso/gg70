# Exact checker of a dissection of the prism l1+l2+l3=1, l_i>=0, |z|<=1 into dodecahedra (the assumptions of Lemma 5.4, congruence classes)
# usage: python tiles_from_vertices.py FILE [control]    control: vertex | swap | drop | metric
# reads only "tiles" (20 lists of 20 points) and "g"; arithmetic in Q, or in Q(sqrt3) for entries [a,b] = a+b*sqrt3
import sys, json, itertools, time
from fractions import Fraction as F
T0 = time.time()

class S:  # a + b sqrt3
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = F(a); s.b = F(b)
    def __add__(s, o): o = o if isinstance(o, S) else S(o); return S(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return S(-s.a, -s.b)
    def __sub__(s, o): o = o if isinstance(o, S) else S(o); return S(s.a - o.a, s.b - o.b)
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o):
        if not isinstance(o, S): return S(s.a * o, s.b * o)
        return S(s.a * o.a + 3 * s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __eq__(s, o): o = o if isinstance(o, S) else S(o); return s.a == o.a and s.b == o.b
    def __hash__(s): return hash((s.a, s.b)) if s.b else hash(s.a)

def sgn(x):
    if not isinstance(x, S): return (x > 0) - (x < 0)
    a, b = x.a, x.b
    sa, sb = (a > 0) - (a < 0), (b > 0) - (b < 0)
    if sa == sb or sb == 0: return sa
    if sa == 0: return sb
    d = a * a - 3 * b * b   # never 0 here
    return sa if d > 0 else sb

def num(x): return S(F(x[0]), F(x[1])) if isinstance(x, list) else F(x)

def die(msg):
    print('REJECTED:', msg); print('secs', round(time.time() - T0)); sys.exit(1)

def det3(a, b, c):
    return a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0]) + a[2] * (b[0] * c[1] - b[1] * c[0])

def orient(p, q, r, s):  # affine coordinates (l1,l2,z)
    f = lambda u: (u[0] - p[0], u[1] - p[1], u[3] - p[3])
    return det3(f(q), f(r), f(s))

def facets(V, name):
    """all facets of conv V as vertex index sets; V must be the 20 vertices"""
    n = len(V)
    if len(set(V)) != n: die(name + ': repeated vertex')
    out = set()
    for i, j, k in itertools.combinations(range(n), 3):
        if any(i in f and j in f and k in f for f in out): continue
        p = V[i]; u = [V[j][t] - p[t] for t in (0, 1, 3)]; w = [V[k][t] - p[t] for t in (0, 1, 3)]
        N = (u[1] * w[2] - u[2] * w[1], u[2] * w[0] - u[0] * w[2], u[0] * w[1] - u[1] * w[0])
        if sgn(N[0]) == sgn(N[1]) == sgn(N[2]) == 0: die(name + ': three vertices on a line')
        pos = neg = 0; on = []
        for m in range(n):
            x = V[m]; s = sgn(N[0] * (x[0] - p[0]) + N[1] * (x[1] - p[1]) + N[2] * (x[3] - p[3]))
            if s > 0: pos += 1
            elif s < 0: neg += 1
            else: on.append(m)
            if pos and neg: break
        else:
            out.add(frozenset(on))
    return out

def flags_structure(fs, name):
    """checks 12 pentagons, 3 at every vertex, 30 edges; returns cyclic faces and adjacency"""
    if len(fs) != 12 or any(len(f) != 5 for f in fs): die('%s: facets %s' % (name, sorted(len(f) for f in fs)))
    for v in range(20):
        if sum(v in f for f in fs) != 3: die(name + ': vertex not in 3 facets')
    ed = {}
    for f, g in itertools.combinations(fs, 2):
        c = f & g
        if len(c) == 2: ed[c] = (f, g)
        elif c: die(name + ': two facets meet in one vertex')
    if len(ed) != 30: die(name + ': edges %d' % len(ed))
    nb = {v: [w for e in ed if v in e for w in e if w != v] for v in range(20)}
    if any(len(x) != 3 for x in nb.values()): die(name + ': valence')
    return ed, nb

def labelings(ed, nb):
    """all orderings of the 20 vertices given by a flag, in a canonical walk; 120 of them, all combinatorially
    equal, exactly when the polytope is a dodecahedron"""
    res = []
    codes = set()
    face_of = {}
    for e, (f, g) in ed.items():
        face_of[e] = (f, g)
    for v in range(20):
        for w in nb[v]:
            for f in face_of[frozenset((v, w))]:
                # breadth-first walk of flags with generators s0,s1,s2
                def s0(x): a, b, h = x; return (b, a, h)
                def s1(x):
                    a, b, h = x
                    c = [y for y in nb[a] if y in h and y != b][0]
                    return (a, c, h)
                def s2(x):
                    a, b, h = x; p, q = face_of[frozenset((a, b))]
                    return (a, b, q if h == p else p)
                st = (v, w, f); idx = {st: 0}; order = [st]; code = []
                for x in order:
                    for s in (s0, s1, s2):
                        y = s(x)
                        if y not in idx: idx[y] = len(order); order.append(y)
                        code.append(idx[y])
                codes.add(tuple(code))
                seen = []; ss = set()
                for x in order:
                    if x[0] not in ss: ss.add(x[0]); seen.append(x[0])
                res.append(seen)
    return res, codes

def main():
    d = json.load(open(sys.argv[1])); ctl = sys.argv[2] if len(sys.argv) > 2 else ''
    g = num(d['g'])
    tiles = [[tuple(num(x) for x in p) for p in t] for t in d['tiles']]
    if ctl == 'vertex':
        p = tiles[0][-1]; e = F(1, 10**6); tiles[0][-1] = (p[0] + e, p[1] - e, p[2], p[3])
        print('control: last vertex of tile 0 moved by 1e-6')
    if ctl == 'swap':   # the same vertex moved in all tiles that hold it (images included): planarity must fail
        q = tiles[0][-1]; e = F(1, 10**6)
        for t in tiles:
            for i, p in enumerate(t):
                if p == q: t[i] = (p[0] + e, p[1] + e, p[2] - 2 * e, p[3])
        print('control: vertex moved consistently in the listed tiles')
    if ctl == 'metric': g = g * F(101, 100); print('control: g multiplied by 101/100')
    if ctl == 'drop': tiles = tiles[:-1]; print('control: last tile dropped')
    print('tiles given', len(tiles), 'g =', d['g'])
    allcodes = set(); info = []
    for i, V in enumerate(tiles):
        if len(V) != 20: die('not 20 vertices')
        for p in V:
            if sgn(p[0] + p[1] + p[2] - 1) != 0: die('sum of l is not 1')
            if min(sgn(p[0]), sgn(p[1]), sgn(p[2]), sgn(1 - p[3]), sgn(1 + p[3])) < 0: die('outside the prism')
        fs = facets(V, 'tile %d' % i)
        ed, nb = flags_structure(fs, 'tile %d' % i)
        lab, codes = labelings(ed, nb)
        allcodes |= codes
        info.append((fs, ed, nb, lab))
    if len(allcodes) != 1: die('a tile is not a dodecahedron')
    print('every tile: convex hull has 12 pentagons, 3 at every vertex, 120 automorphisms, one combinatorial type')
    # images
    G = [(p, s) for p in itertools.permutations(range(3)) for s in (1, -1)]
    allt = {}; sizes = []
    for i, V in enumerate(tiles):
        im = {}
        for p, s in G:
            W = [(v[p[0]], v[p[1]], v[p[2]], v[3] * s) for v in V]
            im.setdefault(frozenset(W), W)
        sizes.append(len(im))
        for k, W in im.items():
            if k in allt: die('two orbits overlap')
            allt[k] = (i, W)
    print('orbit sizes', sizes, 'tiles in the prism', len(allt))
    # facets
    fac = {}; vol = F(0)
    for k, (i, W) in allt.items():
        fs, ed, nb, lab = info[i]
        cen = tuple(sum((w[t] for w in W), F(0)) * F(1, 20) for t in range(4))
        for f in fs:
            fl = sorted(f)
            # cyclic order
            cyc = [fl[0]]
            while len(cyc) < 5:
                cyc.append([y for y in nb[cyc[-1]] if y in f and y not in cyc][0])
            for a in range(1, 4):
                x = orient(cen, W[cyc[0]], W[cyc[a]], W[cyc[a + 1]])
                vol = vol + (x if sgn(x) > 0 else -x)
            key = frozenset(W[y] for y in f)
            fac.setdefault(key, []).append(cen)
    two = one = 0
    for key, cs in fac.items():
        P = list(key)
        if len(cs) == 2:
            s = [sgn(orient(P[0], P[1], P[2], c)) for c in cs]
            if s[0] * s[1] != -1: die('two tiles on one side of a shared facet')
            two += 1
        elif len(cs) == 1:
            on = any(all(sgn(p[t]) == 0 for p in P) for t in range(3)) or any(all(sgn(p[3] - e) == 0 for p in P) for e in (1, -1))
            if not on: die('an unmatched facet that is not in a wall')
            one += 1
        else: die('facet in %d tiles' % len(cs))
    if sgn(vol - 6) != 0: die('volume is wrong')   # prism: area 1/2 in (l1,l2), height 2, so 6*vol = 6
    print('facets in two tiles on opposite sides', two, ', in a wall', one, ', volumes add up exactly to the prism')
    # vertices: weight 1/|stabiliser in the reflection group|
    verts = {v for k in allt for v in k}
    VN = F(0); cnt = {}
    for v in verts:
        z = sum(sgn(v[t]) == 0 for t in range(3)); h = sgn(v[3] - 1) == 0 or sgn(v[3] + 1) == 0
        st = {0: 1, 1: 2, 2: 6}[z] * (2 if h else 1); cnt[st] = cnt.get(st, 0) + 1; VN += F(1, st)
    print('vertices', len(verts), 'by order of the stabiliser in the reflection group', dict(sorted(cnt.items())),
          '; vertices per tile V/N =', VN / len(allt), float(VN / len(allt)))
    # edge degrees in space
    edeg = {}
    for k, (i, W) in allt.items():
        for e in info[i][1]:
            edeg[frozenset(W[y] for y in e)] = edeg.get(frozenset(W[y] for y in e), 0) + 1
    hist = {}
    for e, m in edeg.items():
        w = sum(all(sgn(p[t]) == 0 for p in e) for t in range(3)); h = any(all(sgn(p[3] - x) == 0 for p in e) for x in (1, -1))
        st = {0: 1, 1: 2, 2: 6}[w] * (2 if h else 1)
        hist[m * st] = hist.get(m * st, F(0)) + F(1, st)
    print('edges of the space tiling by number of tiles (per prism):', {k: str(v) for k, v in sorted(hist.items())})
    # congruence
    def dist(p, q): return sum(((p[t] - q[t]) * (p[t] - q[t]) for t in range(3)), F(0)) + g * (p[3] - q[3]) * (p[3] - q[3])
    mats = []
    for i, V in enumerate(tiles):
        mats.append([[dist(p, q) for q in V] for p in V])
    keys = [sorted(((x.a, x.b) if isinstance(x, S) else (x, F(0))) for r in M for x in r) for M in mats]
    cls = []
    for i in range(len(tiles)):
        for c in cls:
            j = c[0]
            if keys[i] != keys[j]: continue
            L0 = info[j][3][0]; Mj = mats[j]; Mi = mats[i]
            if any(all(Mi[L[a]][L[b]] == Mj[L0[a]][L0[b]] for a in range(20) for b in range(a)) for L in info[i][3]):
                c.append(i); break
        else: cls.append([i])
    print('congruence classes (mirror images congruent):', len(cls), [c for c in cls if len(c) > 1])
    if not ctl or ctl == 'metric':
        m = 0
        for t in tiles:
            for p in t:
                for x in p:
                    for y in ((x.a, x.b) if isinstance(x, S) else (x,)): m = max(m, len(str(y)))
        print('longest coordinate, characters', m)
    print('ACCEPTED, secs', round(time.time() - T0))
main()
