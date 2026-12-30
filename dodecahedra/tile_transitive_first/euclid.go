package main

import (
	"fmt"
	"math/big"
	"math/bits"
	"strconv"
	"time"
)

// ---------------------------------------------------------------- point groups

type PG struct {
	name string
	n    int
	mat  [][9]int
	mul  [][]int
	inv  []int
	det  []int
	ord  []int
	tr   []int
	refl []bool
	cls  []int   // class representatives under conjugation in the group
	conj [][]int // conj[h][x] = h x h^-1
	all  []int
	nsg  [][]int // sign of the inner product of the chosen normals of two reflections
	dod  bool    // the tile is a dodecahedron
	nor  [][3]int
}

func mm(a, b [9]int) [9]int {
	var c [9]int
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			for k := 0; k < 3; k++ {
				c[3*i+j] += a[3*i+k] * b[3*k+j]
			}
		}
	}
	return c
}

func mkPG(name string, gens [][9]int) *PG {
	id := [9]int{1, 0, 0, 0, 1, 0, 0, 0, 1}
	idx := map[[9]int]int{id: 0}
	g := &PG{name: name, mat: [][9]int{id}}
	for i := 0; i < len(g.mat); i++ {
		for _, h := range gens {
			c := mm(g.mat[i], h)
			if _, ok := idx[c]; !ok {
				idx[c] = len(g.mat)
				g.mat = append(g.mat, c)
			}
		}
	}
	g.n = len(g.mat)
	g.inv = make([]int, g.n)
	for i, a := range g.mat {
		r := make([]int, g.n)
		for j, b := range g.mat {
			r[j] = idx[mm(a, b)]
			if r[j] == 0 {
				g.inv[i] = j
			}
		}
		g.mul = append(g.mul, r)
		d := a[0]*(a[4]*a[8]-a[5]*a[7]) - a[1]*(a[3]*a[8]-a[5]*a[6]) + a[2]*(a[3]*a[7]-a[4]*a[6])
		g.det = append(g.det, d)
		g.tr = append(g.tr, a[0]+a[4]+a[8])
	}
	for i := range g.mat {
		o, k := 1, i
		for k != 0 {
			k = g.mul[k][i]
			o++
		}
		g.ord = append(g.ord, o)
		g.refl = append(g.refl, o == 2 && g.det[i] == -1 && g.tr[i] == 1)
	}
	for h := range g.mat {
		r := make([]int, g.n)
		for x := range r {
			r[x] = g.mul[g.mul[h][x]][g.inv[h]]
		}
		g.conj = append(g.conj, r)
		g.all = append(g.all, h)
	}
	// invariant metric and normals of the reflections
	var Q [9]int
	for _, a := range g.mat {
		for i := 0; i < 3; i++ {
			for j := 0; j < 3; j++ {
				for k := 0; k < 3; k++ {
					Q[3*i+j] += a[3*k+i] * a[3*k+j]
				}
			}
		}
	}
	nor := make([][3]int, g.n)
	for i, a := range g.mat {
		if !g.refl[i] {
			continue
		}
		for c := 0; c < 3; c++ {
			v := [3]int{-a[c], -a[3+c], -a[6+c]}
			v[c]++
			if v != [3]int{} {
				nor[i] = v
			}
		}
	}
	g.nor = nor
	for i := range g.mat {
		r := make([]int, g.n)
		for j := range r {
			s := 0
			for x := 0; x < 3; x++ {
				for y := 0; y < 3; y++ {
					s += nor[i][x] * Q[3*x+y] * nor[j][y]
				}
			}
			if s > 0 {
				r[j] = 1
			} else if s < 0 {
				r[j] = -1
			}
		}
		g.nsg = append(g.nsg, r)
	}
	seen := make([]bool, g.n)
	for i := range g.mat {
		if !seen[i] {
			g.cls = append(g.cls, i)
			for h := range g.mat {
				seen[g.mul[g.mul[h][i]][g.inv[h]]] = true
			}
		}
	}
	return g
}

var pgs = []*PG{
	mkPG("Oh", [][9]int{{0, -1, 0, 1, 0, 0, 0, 0, 1}, {0, 0, 1, 1, 0, 0, 0, 1, 0}, {-1, 0, 0, 0, -1, 0, 0, 0, -1}}),
	mkPG("D6h", [][9]int{{1, -1, 0, 1, 0, 0, 0, 0, 1}, {0, 1, 0, 1, 0, 0, 0, 0, 1}, {-1, 0, 0, 0, -1, 0, 0, 0, -1}}),
}

// ---------------------------------------------------------------- presentation of the orbifold group

type Rel struct {
	w []int // signed generators, 1-based
	v int   // w has order exactly v; 0: free, see e
	e int   // for free relators the edge orbit
}

type Pres struct {
	ng   int
	det  []int // 1-based
	refl []bool
	rel  []Rel
	line bool   // the point group is known to preserve a line
	mir  []int  // generators that are reflections in faces of the base cell (only if S has no reflection)
	fv   []int  // free relators whose order is forced to be the least one by the vertex curvatures (0: not forced)
	res  []int  // two-stage search: required coset of every generator
	img  []int  // coset of every group element
	forc func() // recomputes fv from vv
	vv   []int  // orders of the free relators, 0 while unknown
	chk  func() bool
	gen  [4][]int // generator (signed, reduced numbering) of the chamber step x -i->; 0 = identity
}

func reduceWord(w []int, refl []bool) []int {
	o := w[:0:0]
	for _, a := range w {
		if a == 0 {
			continue
		}
		if a < 0 && refl != nil && refl[-a] {
			a = -a
		}
		if n := len(o); n > 0 && (o[n-1] == -a || o[n-1] == a && refl != nil && refl[abs(a)]) {
			o = o[:n-1]
		} else {
			o = append(o, a)
		}
	}
	i, j := 0, len(o)-1
	for i < j && (o[i] == -o[j] || o[i] == o[j] && refl != nil && refl[abs(o[i])]) {
		i++
		j--
	}
	return o[i : j+1]
}

func abs(a int) int {
	if a < 0 {
		return -a
	}
	return a
}

// nil if the relations force a rotation or a reflection to be trivial (bad orbifold)
func (q *Q) pres(m []int, L *Leaf) *Pres {
	n := q.n
	par := make([]int, n)
	for i := range par {
		par[i] = -1
	}
	var g [4][]int
	for i := range g {
		g[i] = make([]int, n)
		for x := range g[i] {
			g[i][x] = 1 << 30
		}
	}
	par[0] = 0
	st := []int{0}
	for a := 0; a < len(st); a++ {
		x := st[a]
		for i := 0; i < 3; i++ {
			z := q.s[i][x]
			if par[z] < 0 {
				par[z] = 1 - par[x]
				st = append(st, z)
				g[i][x], g[i][z] = 0, 0
			}
		}
	}
	ng := 0
	det := []int{0}
	refl := []bool{false}
	for i := 0; i < 4; i++ {
		for x := 0; x < n; x++ {
			if g[i][x] != 1<<30 {
				continue
			}
			ng++
			z := q.s[i][x]
			g[i][x] = ng
			d := -1
			if par[z] != par[x] {
				d = 1
			}
			det = append(det, d)
			refl = append(refl, z == x)
			if z != x {
				g[i][z] = -ng
			}
		}
	}
	var rel []Rel
	for i := 0; i < 4; i++ {
		for j := i + 1; j < 4; j++ {
			seen := make([]bool, n)
			for x := 0; x < n; x++ {
				if seen[x] {
					continue
				}
				var w []int
				c, r := x, 0
				for {
					seen[c] = true
					w = append(w, g[i][c])
					c = q.s[i][c]
					seen[c] = true
					w = append(w, g[j][c])
					c = q.s[j][c]
					r++
					if c == x {
						break
					}
				}
				mm := 2
				if i == 0 && j == 1 {
					mm = q.p.q
				} else if i == 1 && j == 2 {
					mm = q.p.deg
				} else if i == 2 && j == 3 {
					mm = m[x]
				}
				if mm%r != 0 {
					panic("m not a multiple of r")
				}
				if L != nil && i == 2 && j == 3 {
					rel = append(rel, Rel{w, 0, L.eo[x]})
					continue
				}
				rel = append(rel, Rel{w, mm / r, 0})
			}
		}
	}
	sub := make([]int, ng+1)
	for i := range sub {
		sub[i] = i
	}
	var look func(a int) int
	look = func(a int) int {
		s := 1
		for {
			if a < 0 {
				a, s = -a, -s
			}
			if a == 0 || sub[a] == a {
				return s * a
			}
			a = sub[a]
		}
	}
	for ch := true; ch; {
		ch = false
		for k := range rel {
			w := rel[k].w
			if len(w) == 0 {
				continue
			}
			for i := range w {
				w[i] = look(w[i])
			}
			w = reduceWord(w, refl)
			rel[k].w = w
			if len(w) == 0 && rel[k].v > 1 {
				return nil
			}
			if rel[k].v != 1 {
				continue
			}
			if len(w) == 1 {
				if refl[abs(w[0])] {
					return nil
				}
				sub[abs(w[0])] = 0
				rel[k].w = nil
				ch = true
			} else if len(w) == 2 && abs(w[0]) != abs(w[1]) {
				a, b := w[0], w[1] // a = b^-1
				if refl[abs(a)] {
					refl[abs(b)] = true
				}
				if refl[abs(b)] {
					refl[abs(a)] = true
				}
				if a > 0 {
					sub[a] = -b
				} else {
					sub[-a] = b
				}
				rel[k].w = nil
				ch = true
			}
		}
	}
	// renumber
	num := make([]int, ng+1)
	P := &Pres{det: []int{0}, refl: []bool{false}}
	for a := 1; a <= ng; a++ {
		if sub[a] == a {
			P.ng++
			num[a] = P.ng
			P.det = append(P.det, det[a])
			P.refl = append(P.refl, refl[a])
		}
	}
	rn := func(a int) int {
		a = look(a)
		if a < 0 {
			return -num[-a]
		}
		return num[a]
	}
	for i := range g {
		P.gen[i] = make([]int, n)
		for x := range g[i] {
			P.gen[i][x] = rn(g[i][x])
		}
	}
	for a := 1; a <= P.ng; a++ {
		if P.refl[a] {
			P.rel = append(P.rel, Rel{[]int{a, a}, 1, 0})
		}
	}
	dd := map[string]bool{}
	for _, r := range rel {
		if len(r.w) == 0 && r.v != 0 {
			continue
		}
		w := make([]int, len(r.w))
		for i, a := range r.w {
			w[i] = rn(a)
		}
		w = reduceWord(w, P.refl)
		k := cyc(w) + fmt.Sprint("^", r.v, r.e)
		if !dd[k] {
			dd[k] = true
			P.rel = append(P.rel, Rel{w, r.v, r.e})
		}
	}
	return P
}

// canonical string of a cyclic word up to inversion
func cyc(w []int) string {
	n := len(w)
	bi, bs := 0, 1
	at := func(i, s, k int) int {
		if s > 0 {
			return w[(i+k)%n]
		}
		return -w[((i-k)%n+n)%n]
	}
	for i := 0; i < n; i++ {
		for _, s := range []int{1, -1} {
			for k := 0; k < n; k++ {
				a, b := at(i, s, k), at(bi, bs, k)
				if a != b {
					if a < b {
						bi, bs = i, s
					}
					break
				}
			}
		}
	}
	b := make([]byte, 0, 2*n)
	for k := 0; k < n; k++ {
		a := at(bi, bs, k)
		b = append(b, byte(a), byte(a>>8), byte(a>>16))
	}
	return string(b)
}

// ---------------------------------------------------------------- homomorphisms and tests

type Res struct {
	homs    int
	verdict int // 0 not crystallographic, 1 crystallographic, 2 undecided
	note    string
	phi     string
}

func (q *Q) euclid(m []int) Res {
	var R Res
	P := q.pres(m, nil)
	if P == nil {
		R.note = "bad"
		return R
	}
	for _, G := range pgs {
		val := make([]int, P.ng+1)
		for i := range val {
			val[i] = -1
		}
		stop := false
		P.homs(G, val, G.all, func() {
			if stop {
				return
			}
			R.homs++
			v, note := P.test(G, val)
			if v < 0 {
				R.verdict = 0
				stop = true
				return
			}
			if v == 1 || v == 2 && R.verdict == 0 {
				R.verdict = v
				R.note = note
				R.phi = G.name + " " + fmt.Sprint(val[1:])
			}
			if v == 1 {
				stop = true
			}
		}, &stop)
		if stop {
			break
		}
	}
	return R
}

// all homomorphisms up to conjugation in G; cent = centralizer of the values chosen so far
func (P *Pres) homs(G *PG, val []int, cent []int, f func(), stop *bool) {
	if *stop {
		return
	}
	stat2[1]++
	var setA [40]int
	set := setA[:0]
	ok := true
	bestG, bestS := 0, 1<<30
	var fvA [64]int
	if P.forc != nil {
		copy(fvA[:], P.fv)
	}
	for ch := true; ch && ok; {
		ch = false
		bestG, bestS = 0, 1<<30
		for i := range P.vv {
			P.vv[i] = 0
		}
		for _, r := range P.rel {
			un, ug, two := 0, 0, 0
			for _, a := range r.w {
				if val[abs(a)] < 0 {
					un++
					if ug != 0 && ug != abs(a) {
						two = 1
					}
					ug = abs(a)
				}
			}
			if un == 0 {
				c := 0
				for _, a := range r.w {
					if a > 0 {
						c = G.mul[c][val[a]]
					} else {
						c = G.mul[c][G.inv[val[-a]]]
					}
				}
				if r.v == 0 {
					P.vv[r.e] = G.ord[c]
					if P.fv[r.e] != 0 && P.fv[r.e] != G.ord[c] {
						ok = false
						break
					}
					continue
				}
				if G.ord[c] != r.v {
					ok = false
					break
				}
				continue
			}
			if un == 1 && (r.v == 1 || r.v == 0 && P.fv[r.e] == 1) {
				// u * g^s * t = 1
				c, d, s := 0, 0, 0
				for _, a := range r.w {
					if abs(a) == ug {
						s = 1
						if a < 0 {
							s = -1
						}
						continue
					}
					e := val[abs(a)]
					if a < 0 {
						e = G.inv[e]
					}
					if s == 0 {
						c = G.mul[c][e]
					} else {
						d = G.mul[d][e]
					}
				}
				// g^s = c^-1 d^-1
				e := G.mul[G.inv[c]][G.inv[d]]
				if s < 0 {
					e = G.inv[e]
				}
				if G.det[e] != P.det[ug] || P.refl[ug] && !G.refl[e] {
					ok = false
					break
				}
				val[ug] = e
				set = append(set, ug)
				ch = true
				continue
			}
			sc := 100*un + len(r.w)
			if two == 0 {
				sc = 100 + len(r.w)
			}
			if r.v == 0 && P.fv[r.e] == 0 {
				sc += 40
			}
			if sc < bestS {
				bestS, bestG = sc, ug
			}
		}
		if ok && !ch && P.forc != nil {
			n := 0
			for _, v := range P.fv {
				if v != 0 {
					n++
				}
			}
			if !P.chk() {
				ok = false
				break
			}
			P.forc()
			for _, v := range P.fv {
				if v != 0 {
					n--
				}
			}
			if n != 0 {
				ch = true
			}
		}
	}
	if ok && len(P.mir) > 1 && !P.chamber(G, val) {
		ok = false
	}
	if ok {
		if bestG == 0 {
			for a := 1; a <= P.ng; a++ {
				if val[a] < 0 {
					bestG = a
				}
			}
		}
		if bestG == 0 {
			f()
		} else {
			for e := 0; e < G.n; e++ {
				if G.det[e] != P.det[bestG] || P.refl[bestG] && !G.refl[e] || P.res != nil && P.img[e] != P.res[bestG] {
					continue
				}
				least := true
				for _, h := range cent {
					if G.conj[h][e] < e {
						least = false
						break
					}
				}
				if !least {
					continue
				}
				var cA [48]int
				c := cent
				if len(cent) > 1 {
					c = cA[:0]
					for _, h := range cent {
						if G.conj[h][e] == e {
							c = append(c, h)
						}
					}
				}
				val[bestG] = e
				P.homs(G, val, c, f, stop)
				val[bestG] = -1
			}
		}
	}
	for _, a := range set {
		val[a] = -1
	}
	if P.forc != nil {
		copy(P.fv, fvA[:])
	}
}

const pr = 1000003

func modp(a int) int {
	a %= pr
	if a < 0 {
		a += pr
	}
	return a
}

func rankMod(M [][]int) int {
	r := 0
	if len(M) == 0 {
		return 0
	}
	nc := len(M[0])
	for c := 0; c < nc && r < len(M); c++ {
		p := -1
		for i := r; i < len(M); i++ {
			if M[i][c] != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		M[r], M[p] = M[p], M[r]
		iv := 1
		for e, b := pr-2, M[r][c]; e > 0; e >>= 1 {
			if e&1 == 1 {
				iv = iv * b % pr
			}
			b = b * b % pr
		}
		for j := c; j < nc; j++ {
			M[r][j] = M[r][j] * iv % pr
		}
		for i := r + 1; i < len(M); i++ {
			if f := M[i][c]; f != 0 {
				for j := c; j < nc; j++ {
					M[i][j] = modp(M[i][j] - f*M[r][j])
				}
			}
		}
		r++
	}
	return r
}

// rows of the linear system for the translation parts
func (P *Pres) cocycles(G *PG, val []int) [][]int {
	var M [][]int
	for _, r := range P.rel {
		// translation of w = sum (prefix) t_a ; w^v: (1+R+..+R^(v-1)) t_w = 0
		c := 0
		coef := make([][9]int, P.ng+1)
		add := func(g int, m [9]int, s int) {
			for i := range m {
				coef[g][i] += s * m[i]
			}
		}
		for _, a := range r.w {
			if a > 0 {
				add(a, G.mat[c], 1)
				c = G.mul[c][val[a]]
			} else {
				c = G.mul[c][G.inv[val[-a]]]
				add(-a, G.mat[c], -1)
			}
		}
		var N [9]int
		e := 0
		for k := 0; k < r.v; k++ {
			for i := range N {
				N[i] += G.mat[e][i]
			}
			e = G.mul[e][c]
		}
		for i := 0; i < 3; i++ {
			row := make([]int, 3*P.ng)
			nz := false
			for g := 1; g <= P.ng; g++ {
				x := mm(N, coef[g])
				for j := 0; j < 3; j++ {
					row[3*(g-1)+j] = x[3*i+j]
					if x[3*i+j] != 0 {
						nz = true
					}
				}
			}
			if nz {
				M = append(M, row)
			}
		}
	}
	return M
}

func (G *PG) closure(gens []int) []int {
	in := make([]bool, G.n)
	in[0] = true
	L := []int{0}
	for i := 0; i < len(L); i++ {
		for _, g := range gens {
			c := G.mul[L[i]][g]
			if !in[c] {
				in[c] = true
				L = append(L, c)
			}
		}
	}
	return L
}

var stat [12]int64

func (P *Pres) test(G *PG, val []int) (int, string) {
	stat[0]++
	im := G.closure(val[1:])
	t1, t2 := 0, 0
	for _, e := range im {
		t1 += G.tr[e]
		t2 += G.tr[e] * G.tr[e]
	}
	fix, end := t1/len(im), t2/len(im)
	M := P.cocycles(G, val)
	for _, r := range M {
		for j := range r {
			r[j] = modp(r[j])
		}
	}
	h1 := 3*P.ng - rankMod(M) - (3 - fix)
	if h1 < end { // over Q the dimension is at most the one modulo p: too small, rejected exactly
		return 0, ""
	}
	stat[1]++
	// kernel by Reidemeister-Schreier on the cosets = elements of the image
	pos := make([]int, G.n)
	for i := range pos {
		pos[i] = -1
	}
	for i, e := range im {
		pos[e] = i
	}
	id := make([][]int, len(im))
	for i := range id {
		id[i] = make([]int, P.ng+1)
		for a := range id[i] {
			id[i][a] = -1
		}
	}
	seen := make([]bool, len(im))
	seen[0] = true
	st := []int{0}
	for k := 0; k < len(st); k++ {
		for a := 1; a <= P.ng; a++ {
			z := pos[G.mul[im[st[k]]][val[a]]]
			if !seen[z] {
				seen[z] = true
				id[st[k]][a] = 0
				st = append(st, z)
			}
			y := pos[G.mul[im[st[k]]][G.inv[val[a]]]]
			if !seen[y] {
				seen[y] = true
				id[y][a] = 0
				st = append(st, y)
			}
		}
	}
	n := 0
	for i := range id {
		for a := 1; a <= P.ng; a++ {
			if id[i][a] < 0 {
				n++
				id[i][a] = n
			}
		}
	}
	T := &Tz{}
	for i := range im {
		for _, r := range P.rel {
			var w []int
			c := im[i]
			for k := 0; k < r.v; k++ {
				for _, a := range r.w {
					if a > 0 {
						w = append(w, id[pos[c]][a])
						c = G.mul[c][val[a]]
					} else {
						c = G.mul[c][G.inv[val[-a]]]
						w = append(w, -id[pos[c]][-a])
					}
				}
			}
			if c != im[i] {
				panic("kernel word does not close")
			}
			T.rel = append(T.rel, w)
		}
	}
	T.ng = n
	// H1(K;F_p) must have dimension 3 for every p: first p = 2 with bit rows, then a large p
	if b := n - rank2(T.rel, n); b > 6 {
		// a crystallographic group H of dimension <= 3 has dim Hom(H,F_2) <= dim Hom(L,F_2) + dim Hom(P,F_2) <= 3 + 3, and
		// every subgroup of finite index of a crystallographic group is crystallographic: the whole symbol is rejected
		return -1, ""
	} else if b != 3 {
		return 0, ""
	}
	stat[6]++
	if !P.charTest(G, val, im) {
		return 0, ""
	}
	stat[4]++
	if !doubleCovers(T.rel, n) {
		stat[8]++
		return 0, ""
	}
	T.simplify(true)
	stat[11]++
	if r, t := T.h1(); r != 3 || t != "" {
		return 0, ""
	}
	if len(T.gens()) <= 80 && !T.coverTest() {
		stat[8]++
		return 0, ""
	}
	stat[10]++
	T.simplify(false)
	rk, tor := T.h1()
	if rk != 3 || tor != "" {
		return 0, ""
	}
	stat[2]++
	for T.central() {
	}
	if T.isZ3() {
		return 1, fmt.Sprintf("P%d end%d h%d", len(im), end, h1)
	}
	if !T.coverTest() {
		stat[8]++
		return 0, ""
	}
	if s := T.nonabelianQuotient(); s != "" {
		stat[3]++
		return 0, ""
	}
	return 2, fmt.Sprintf("P%d end%d h%d gens%d %s", len(im), end, h1, len(T.gens()), T.str())
}

// For G crystallographic with point group im: dim H^1(G;W) is the multiplicity of W in V for every rational
// representation W of im. Tested for W = chi and W = V*chi, chi the +-1 characters. Dimensions modulo p are upper bounds
// of the rational ones, so "too small" is exact; "too large" is confirmed by an integer rank.
func (P *Pres) charTest(G *PG, val []int, im []int) bool {
	for _, chi := range G.characters(val[1:], im) {
		m1, m2, tv, fv := 0, 0, 0, 0
		for _, e := range im {
			m1 += chi[e] * G.tr[e]
			m2 += chi[e] * G.tr[e] * G.tr[e]
			tv += chi[e]
			fv += chi[e] * G.tr[e]
		}
		n := len(im)
		m1, m2, tv, fv = m1/n, m2/n, tv/n, fv/n
		if P.wrong(P.twisted(G, val, chi, 1), P.ng-(1-tv), m1) || P.wrong(P.twisted(G, val, chi, 3), 3*P.ng-(3-fv), m2) {
			return false
		}
	}
	return true
}

// is nc - rank(M) different from want?
func (P *Pres) wrong(M [][]int, nc, want int) bool {
	C := make([][]int, len(M))
	for i, r := range M {
		C[i] = make([]int, len(r))
		for j, x := range r {
			C[i][j] = modp(x)
		}
	}
	h := nc - rankMod(C)
	if h < want {
		return true
	}
	return h > want && nc-rankBig(M) > want
}

func rankBig(M [][]int) int {
	var B [][]*big.Int
	for _, r := range M {
		b := make([]*big.Int, len(r))
		for j, x := range r {
			b[j] = big.NewInt(int64(x))
		}
		B = append(B, b)
	}
	if len(B) == 0 {
		return 0
	}
	r, nc := 0, len(B[0])
	prev := big.NewInt(1)
	t, u := new(big.Int), new(big.Int)
	for c := 0; c < nc && r < len(B); c++ {
		p := -1
		for i := r; i < len(B); i++ {
			if B[i][c].Sign() != 0 {
				p = i
				break
			}
		}
		if p < 0 {
			continue
		}
		B[r], B[p] = B[p], B[r]
		for i := r + 1; i < len(B); i++ {
			for j := c + 1; j < nc; j++ {
				t.Mul(B[i][j], B[r][c])
				u.Mul(B[i][c], B[r][j])
				t.Sub(t, u)
				B[i][j] = new(big.Int).Quo(t, prev)
			}
			B[i][c] = new(big.Int)
		}
		prev = B[r][c]
		r++
	}
	return r
}

// cocycle equations for the representation chi (d=1) or V*chi (d=3)
func (P *Pres) twisted(G *PG, val []int, chi []int, d int) [][]int {
	rep := func(e int) [9]int {
		m := G.mat[e]
		if d == 1 {
			m = [9]int{1}
		}
		for i := range m {
			m[i] *= chi[e]
		}
		return m
	}
	var M [][]int
	coef := make([][9]int, P.ng+1)
	for _, r := range P.rel {
		for i := range coef {
			coef[i] = [9]int{}
		}
		c := 0
		for _, a := range r.w {
			s, g := 1, a
			if a < 0 {
				s, g = -1, -a
				c = G.mul[c][G.inv[val[g]]]
			}
			m := rep(c)
			for i := range m {
				coef[g][i] += s * m[i]
			}
			if a > 0 {
				c = G.mul[c][val[g]]
			}
		}
		var N [9]int
		e := 0
		for k := 0; k < r.v; k++ {
			m := rep(e)
			for i := range N {
				N[i] += m[i]
			}
			e = G.mul[e][c]
		}
		for i := 0; i < d; i++ {
			row := make([]int, d*P.ng)
			nz := false
			for g := 1; g <= P.ng; g++ {
				x := mm(N, coef[g])
				for j := 0; j < d; j++ {
					row[d*(g-1)+j] = x[3*i+j]
					nz = nz || x[3*i+j] != 0
				}
			}
			if nz {
				M = append(M, row)
			}
		}
	}
	return M
}

func (G *PG) characters(gens []int, im []int) [][]int {
	// distinct generators of the image
	set := map[int]bool{}
	var g []int
	for _, x := range gens {
		if x != 0 && !set[x] {
			set[x] = true
			g = append(g, x)
		}
	}
	// reduce to an irredundant generating sequence
	var h []int
	size := 1
	for _, x := range g {
		if n := len(G.closure(append(append([]int{}, h...), x))); n > size {
			h = append(h, x)
			size = n
		}
	}
	var R [][]int
	for mask := 0; mask < 1<<uint(len(h)); mask++ {
		chi := make([]int, G.n)
		chi[0] = 1
		L := []int{0}
		ok := true
		for i := 0; i < len(L) && ok; i++ {
			for k, x := range h {
				s := 1
				if mask>>uint(k)&1 == 1 {
					s = -1
				}
				c := G.mul[L[i]][x]
				if chi[c] == 0 {
					chi[c] = s * chi[L[i]]
					L = append(L, c)
				} else if chi[c] != s*chi[L[i]] {
					ok = false
					break
				}
			}
		}
		if ok {
			R = append(R, chi)
		}
	}
	return R
}

func rank2(rel [][]int, n int) int {
	w := n/64 + 1
	piv := make([][]uint64, n+1)
	r := 0
	for _, x := range rel {
		b := make([]uint64, w)
		for _, a := range x {
			a = abs(a)
			if a > 0 {
				b[a/64] ^= 1 << uint(a%64)
			}
		}
		for {
			l := -1
			for i, y := range b {
				if y != 0 {
					l = 64*i + bits.TrailingZeros64(y)
					break
				}
			}
			if l < 0 {
				break
			}
			if piv[l] == nil {
				piv[l] = b
				r++
				break
			}
			for i, y := range piv[l] {
				b[i] ^= y
			}
		}
	}
	return r
}

// all homomorphisms to Z/2 (three-dimensional here) and the F_2-homology of the seven double covers; false if one of them
// does not have dimension 3 (a subgroup of index 2 of Z^3 is Z^3)
func doubleCovers(rel [][]int, n int) bool {
	w := n/64 + 1
	piv := make([][]uint64, n+1)
	for _, x := range rel {
		b := make([]uint64, w)
		for _, a := range x {
			if a = abs(a); a > 0 {
				b[a/64] ^= 1 << uint(a%64)
			}
		}
		for i := 0; i < w; {
			if b[i] == 0 {
				i++
				continue
			}
			l := 64*i + bits.TrailingZeros64(b[i])
			if piv[l] == nil {
				piv[l] = b
				break
			}
			for j := i; j < w; j++ {
				b[j] ^= piv[l][j]
			}
		}
	}
	var free []int
	for a := 1; a <= n; a++ {
		if piv[a] == nil {
			free = append(free, a)
		}
	}
	if len(free) != 3 {
		return false
	}
	// back substitution: pivot rows have their pivot at the lowest set bit
	var H [3][]bool
	for k := range H {
		h := make([]bool, n+1)
		h[free[k]] = true
		for a := n; a >= 1; a-- {
			if piv[a] == nil {
				continue
			}
			s := false
			for i := a / 64; i < w; i++ {
				y := piv[a][i]
				for y != 0 {
					l := 64*i + bits.TrailingZeros64(y)
					y &= y - 1
					if l != a && h[l] {
						s = !s
					}
				}
			}
			h[a] = s
		}
		H[k] = h
	}
	for c := 1; c < 8; c++ {
		chi := make([]int, n+1)
		for a := range chi {
			for k := range H {
				if c>>uint(k)&1 == 1 && H[k][a] {
					chi[a] ^= 1
				}
			}
		}
		t := 1
		for chi[t] == 0 {
			t++
		}
		// generators a (sheet 0) and n+a (sheet 1); the lift of t starting in sheet 0 is the tree
		id := func(s, a int) int {
			if s == 0 && a == t {
				return 0
			}
			return s*n + a
		}
		var R [][]int
		for _, x := range rel {
			for s0 := 0; s0 < 2; s0++ {
				s := s0
				r := make([]int, 0, len(x))
				for _, a := range x {
					if a > 0 {
						r = append(r, id(s, a))
						s ^= chi[a]
					} else if a < 0 {
						s ^= chi[-a]
						r = append(r, id(s, -a))
					}
				}
				R = append(R, r)
			}
		}
		if 2*n-1-rank2(R, 2*n) != 3 {
			return false
		}
	}
	return true
}

// all homomorphisms of the group of a gluing to the crystallographic point groups, the orders of the edge rotations being
// read off from the homomorphism; every pair (edge numbers, homomorphism) is tested. Returns results per branching.
var maxT, _ = strconv.ParseFloat(opt("maxsec"), 64)
var timedOut bool

// control: weak search, the simplicial test only at the end
var lateStrict = opt("late") != ""

func (q *Q) euclidAll(L *Leaf, f func(m []int, r Res)) {
	P := q.pres(make([]int, q.n), L)
	if P == nil {
		return
	}
	P.vv = make([]int, len(L.rs))
	if !q.srefl {
		for x := 0; x < q.n; x++ {
			if q.s[3][x] == x {
				a := abs(P.gen[3][x])
				have := false
				for _, b := range P.mir {
					have = have || a == b
				}
				if !have {
					P.mir = append(P.mir, a)
				}
			}
		}
	}
	P.chk = func() bool {
		for e, v := range P.vv {
			if v > 0 && v*L.rs[e] < 3 {
				return false
			}
		}
		return q.check(L, P.vv)
	}
	P.fv = make([]int, len(L.rs))
	P.forc = func() { q.forced(L, P.vv, P.fv) }
	var S *BrSet
	if !L.over {
		S = mkBr(L)
		P.chk = func() bool { return S.narrow(L, P.vv, P.fv, true) }
		P.forc = func() {}
	}
	lk := map[string]bool{}
	dead := map[string]bool{}
	t0 := time.Now()
	if quos == nil {
		for _, G := range pgs {
			quos = append(quos, mkQuo(G))
			lins = append(lins, mkLin(G, quos[len(quos)-1]))
		}
	}
	for gi, G := range pgs {
		U := quos[gi]
		P.img = U.img
		P.line = strict && G.dod && !q.srefl && len(P.mir) > 0 && G.name == "Oh"
		val := make([]int, P.ng+1)
		for i := range val {
			val[i] = -1
		}
		stop := false
		{
			q.stage1(P, U, L, S, func(res, fv []int) {
				if P.ng <= 20 && !P.linear(lins[gi], U, res, fv) {
					return
				}
				stat2[2]++
				P.res = append([]int{}, res...)
				copy(P.fv, fv)
				var cent []int
				for _, h := range G.all {
					ok := true
					for _, x := range P.res[1:] {
						ok = ok && U.conj[U.img[h]][x] == x
					}
					if ok {
						cent = append(cent, h)
					}
				}
				if maxT > 0 && time.Since(t0).Seconds() > maxT {
					timedOut = true
					return
				}
				P.homs(G, val, cent, func() {
					if stat2[1]&1023 == 0 && maxT > 0 && time.Since(t0).Seconds() > maxT {
						timedOut = true
						stop = true
					}
					if stop {
						return
					}
					if strict || lateStrict {
						k := fmt.Sprint(P.vv)
						ok, h := lk[k]
						if !h {
							ok = q.simplicial(P, G, val)
							lk[k] = ok
						}
						if !ok {
							return
						}
					}
					vk := fmt.Sprint(P.vv)
					if dead[vk] {
						return
					}
					P2 := &Pres{ng: P.ng, det: P.det, refl: P.refl}
					for _, r := range P.rel {
						if r.v == 0 {
							r.v = P.vv[r.e]
						}
						P2.rel = append(P2.rel, r)
					}
					m := make([]int, q.n)
					for x := range m {
						m[x] = P.vv[L.eo[x]] * L.rs[L.eo[x]]
					}
					var r Res
					r.homs = 1
					r.verdict, r.note = P2.test(G, val)
					if r.verdict < 0 {
						r.verdict = 0
						dead[vk] = true
					}
					if r.verdict > 0 {
						// numbering of the generators of the final presentation of the symbol
						r = q.euclid(m)
					}
					f(m, r)
				}, &stop)
			})
		}
	}
}

// are all vertex links simplicial complexes? The link sphere of a vertex is the component of (1,x) in the cover with
// chambers (group element, chamber): the homomorphism is faithful on vertex groups when it is exact on rotations and
// reflections up to the element -1, so a component could only be a quotient of the sphere; then a violation is reported
// only if the component has the full size 4*|orbit curvature group|.
func (q *Q) simplicial(P *Pres, G *PG, val []int) bool {
	n := q.n
	ev := func(k, x int) int {
		a := P.gen[k][x]
		if a > 0 {
			return val[a]
		} else if a < 0 {
			return G.inv[val[-a]]
		}
		return 0
	}
	id := make([]int, G.n*n)
	for i := range id {
		id[i] = -1
	}
	done := make([]bool, n)
	for x0 := 0; x0 < n; x0++ {
		if done[x0] {
			continue
		}
		st := []int{x0}
		id[x0] = 0
		var nb [4][]int
		for i := 0; i < len(st); i++ {
			e, x := st[i]/n, st[i]%n
			done[x] = true
			for k := 1; k < 4; k++ {
				z := G.mul[e][ev(k, x)]*n + q.s[k][x]
				if id[z] < 0 {
					id[z] = len(st)
					st = append(st, z)
				}
				nb[k] = append(nb[k], id[z])
			}
		}
		N := len(st)
		// Euler characteristic 2: the component is the sphere itself and not a proper quotient
		cls := func(a, b int) ([]int, int) {
			o := make([]int, N)
			for i := range o {
				o[i] = -1
			}
			c := 0
			for i := 0; i < N; i++ {
				if o[i] >= 0 {
					continue
				}
				t := []int{i}
				o[i] = c
				for j := 0; j < len(t); j++ {
					for _, z := range []int{nb[a][t[j]], nb[b][t[j]]} {
						if o[z] < 0 {
							o[z] = c
							t = append(t, z)
						}
					}
				}
				c++
			}
			return o, c
		}
		V, nv := cls(2, 3)
		E, ne := cls(1, 3)
		_, nt := cls(1, 2)
		if nv-ne+nt != 2 {
			stat2[0]++
			continue
		}
		end := make([][2]int, ne)
		for i := range end {
			end[i] = [2]int{-1, -1}
		}
		for i := 0; i < N; i++ {
			e, v := E[i], V[i]
			if end[e][0] < 0 || end[e][0] == v {
				end[e][0] = v
			} else {
				end[e][1] = v
			}
		}
		seen := map[int]bool{}
		for _, p := range end {
			a, b := p[0], p[1]
			if b < 0 {
				return false // a loop
			}
			if a > b {
				a, b = b, a
			}
			if seen[a*nv+b] {
				return false // a double edge
			}
			seen[a*nv+b] = true
		}
	}
	return true
}

var stat2 [8]int64

// If S has no reflection, no mirror of G meets the interior of the base cell C, so C lies in one chamber D of the group
// generated by the reflections of G, and the mirrors of the faces of C are walls of D. The outer normals of two walls of a
// Euclidean chamber are equal or have inner product <= 0. False if no choice of signs of the normals allows this.
func (P *Pres) chamber(G *PG, val []int) bool {
	var sg [64]int
	n := len(P.mir)
	if strict && G.dod { // then D is a slab or a polygon times a line: all normals are orthogonal to one direction
		u, v := -1, -1
		for _, g := range P.mir {
			w := val[g]
			if w < 0 || w == u || w == v {
				continue
			}
			if u < 0 {
				u = w
			} else if v < 0 {
				v = w
			} else {
				a, b, c := G.nor[u], G.nor[v], G.nor[w]
				if a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]) != 0 {
					return false
				}
			}
		}
	}
	for s := 0; s < n; s++ {
		if sg[s] != 0 || val[P.mir[s]] < 0 {
			continue
		}
		sg[s] = 1
		st := []int{s}
		for i := 0; i < len(st); i++ {
			a := val[P.mir[st[i]]]
			for j := 0; j < n; j++ {
				b := val[P.mir[j]]
				if b < 0 || b == a {
					continue
				}
				t := G.nsg[a][b]
				if t == 0 {
					continue
				}
				w := -t * sg[st[i]]
				if sg[j] == 0 {
					sg[j] = w
					st = append(st, j)
				} else if sg[j] != w {
					return false
				}
			}
		}
	}
	return true
}

// fv[e] = least order for every edge orbit whose next larger order would make the curvature of some vertex too small
func (q *Q) forced(L *Leaf, v, fv []int) {
	for w := range L.cnt {
		k := 0.0
		for e, c := range L.cnt[w] {
			if c == 0 {
				continue
			}
			if v[e] == 0 {
				k += float64(c) * (1/float64(least(L.rs[e])) - q.off)
			} else {
				k += float64(c) * (1/float64(v[e]*L.rs[e]) - q.off)
			}
		}
		for e, c := range L.cnt[w] {
			if c == 0 || v[e] != 0 || fv[e] != 0 {
				continue
			}
			m := least(L.rs[e])
			if k+float64(c)*(1/float64(nextDeg(L.rs[e]))-1/float64(m)) < kmin {
				fv[e] = m / L.rs[e]
			}
		}
	}
}
