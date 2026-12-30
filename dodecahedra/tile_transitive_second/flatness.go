package main

import (
	"bufio"
	"encoding/hex"
	"fmt"
	"math"
	"math/bits"
	"os"
	"time"
)

// ---------- point groups Oh and D6h as integer matrices ----------

type Mat [3][3]int64

func mm(a, b Mat) (c Mat) {
	for i := 0; i < 3; i++ {
		for j := 0; j < 3; j++ {
			for k := 0; k < 3; k++ {
				c[i][j] += a[i][k] * b[k][j]
			}
		}
	}
	return
}
func mv(a *Mat, v [3]int64) (w [3]int64) {
	for i := 0; i < 3; i++ {
		w[i] = a[i][0]*v[0] + a[i][1]*v[1] + a[i][2]*v[2]
	}
	return
}
func det3(a, b, c [3]int64) int64 {
	return a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0])
}

type PG struct {
	name string
	n    int
	m    []Mat
	mul  [48][48]uint8
	inv  [48]uint8
	det  [48]int8
	tr   [48]int64
	ord  [48]int
	six  [48]bool // rotation part of order 6
}

func newPG(name string, gens []Mat) *PG {
	id := Mat{{1, 0, 0}, {0, 1, 0}, {0, 0, 1}}
	idx := map[Mat]int{id: 0}
	G := &PG{name: name, m: []Mat{id}}
	for i := 0; i < len(G.m); i++ {
		for _, g := range gens {
			h := mm(G.m[i], g)
			if _, ok := idx[h]; !ok {
				idx[h] = len(G.m)
				G.m = append(G.m, h)
			}
		}
	}
	G.n = len(G.m)
	for i := range G.m {
		for j := range G.m {
			k := idx[mm(G.m[i], G.m[j])]
			G.mul[i][j] = uint8(k)
			if k == 0 {
				G.inv[i] = uint8(j)
			}
		}
		a := G.m[i]
		G.det[i] = int8(det3(a[0], a[1], a[2]))
		G.tr[i] = a[0][0] + a[1][1] + a[2][2]
		G.six[i] = G.tr[i]*int64(G.det[i]) == 2
	}
	for i := range G.m {
		k, j := 1, i
		for j != 0 {
			j = int(G.mul[j][i])
			k++
		}
		G.ord[i] = k
	}
	return G
}

var groups = []*PG{
	newPG("Oh", []Mat{{{0, -1, 0}, {1, 0, 0}, {0, 0, 1}}, {{0, 0, 1}, {1, 0, 0}, {0, 1, 0}}, {{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}}}),
	newPG("D6h", []Mat{{{1, -1, 0}, {1, 0, 0}, {0, 0, 1}}, {{0, 1, 0}, {1, 0, 0}, {0, 0, 1}}, {{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}}}),
	newPG("D4h", []Mat{{{0, -1, 0}, {1, 0, 0}, {0, 0, 1}}, {{0, 1, 0}, {1, 0, 0}, {0, 0, 1}}, {{-1, 0, 0}, {0, -1, 0}, {0, 0, -1}}}),
}

// ---------- statistics ----------

type Stats struct {
	glue, vvec, vsym, homs, homsym      int64 // gluings, order vectors, homs passing the links, symbols with such a hom
	rH1small, rH1big, rRank, rVol, surv int64 // fate of the homs
	survsym, hard                       int64
	noV                                 int64
	rLink                               int64 // homs of degree one rejected by a link with a loop or a double edge (-late)
	many                                int64 // symbols with too many homomorphisms to Z/2 or Z/3
	hK, flatSym                         int64 // survivors whose kernel fails the homology test; symbols left after it
}

func (s *Stats) add(t *Stats) {
	s.glue += t.glue
	s.vvec += t.vvec
	s.vsym += t.vsym
	s.homs += t.homs
	s.homsym += t.homsym
	s.rH1small += t.rH1small
	s.rH1big += t.rH1big
	s.rRank += t.rRank
	s.rVol += t.rVol
	s.surv += t.surv
	s.survsym += t.survsym
	s.hard += t.hard
	s.noV += t.noV
	s.many += t.many
	s.rLink += t.rLink
	s.hK += t.hK
	s.flatSym += t.flatSym
}
func (s *Stats) print() {
	fmt.Printf("  gluings %d (without orders %d) symbols %d symbols with hom %d homs %d | rejected: H1 small %d, H1 large %d, rank %d, degree %d | degree one %d homs %d symbols | kernel homology rejects %d homs, LEFT %d symbols, overflow %d, order vectors with too large Hom to Z/2, Z/3: %d, links rejected late: %d\n",
		s.glue, s.noV, s.vsym, s.homsym, s.homs, s.rH1small, s.rH1big, s.rRank, s.rVol, s.surv, s.survsym, s.hK, s.flatSym, s.hard, s.many, s.rLink)
}

// ---------- tester ----------

type Tok struct {
	s   int16 // index in S if gen < 0
	gen int8
	inv bool
	l   int16
	r   int16
}

type Tester struct {
	X      *Sys
	strict bool
	st     Stats
	verb   int
	psi    [3][][]uint8 // embeddings of S per group, S index -> element
	cent   [3][][]uint8 // centralizers
	E      *Enum
	s3     []int16
	// generators
	ng   int
	grep []int16 // chamber x0 of a generator
	tok  []Tok   // gamma(x) for every chamber
	// edge classes
	ec   []int16
	ne   int
	er   []int
	erep []int16
	word [][]Tok
	// vertex classes
	vc     []int16
	nv     int
	vsz    []int
	vrep   []int16
	v      []int
	vn     []int // expected group order
	seen   []int32
	stamp  int32
	states [][]State
	k      int // current group
	ps     []uint8
	a      []int // assignment
	dom    [][]bool
	gm     []uint8
	si     int
	key    []byte
	fo     *bufio.Writer
	rnd    uint64
	aut    [][]int16 // stabilizer of the gluing
	rel    []Rel
	cst    [][]uint8
	gin    [][]int16
	occ    [][]int16
	unk    []int16
	trail  []int8
	queue  []int16
	// lazy edge classes: period at most 2 (the order is at least 2 anyway), or the (s2,s3)-orbit is a path
	// (mirrors) with period at most 4; their orders are read off
	// from the homomorphism instead of being listed first
	lazy     []bool
	nlazy    int
	lknown   []bool
	cnt      [][]float64
	vlazy    []bool  // vertex class with a lazy edge
	atE      [][]int // vertex classes of an edge class
	atV      [][]int
	marks    map[string]*[3]bool
	dcache   map[[2]int][][]bool
	useLemma bool
	fa       Fast
	inc1     inc
	rbuf     [][]int64
	ninv     [1024]uint64
	lb       [4][]uint8 // labels of s1, s2 for the embedding of S in use
	lbS      *uint8
}

type State struct {
	x int16
	p uint8
}

func newTester(X *Sys, strict bool) *Tester {
	T := &Tester{X: X, strict: strict, rnd: 88172645463325252}
	T.E = newEnum(X, strict)
	T.seen = make([]int32, X.n*48)
	T.gm = make([]uint8, X.n)
	for k, G := range groups {
		T.mkpsi(k, G)
	}
	return T
}

func (T *Tester) mkpsi(k int, G *PG) {
	X := T.X
	P := X.P
	// generators of S
	var gens []int16
	cl := map[int16]bool{0: true}
	for _, s := range X.S {
		if cl[s] {
			continue
		}
		gens = append(gens, s)
		l := []int16{0}
		cl = map[int16]bool{0: true}
		for i := 0; i < len(l); i++ {
			for _, g := range gens {
				h := P.mul[l[i]][g]
				if !cl[h] {
					cl[h] = true
					l = append(l, h)
				}
			}
		}
	}
	img := make([]uint8, len(gens))
	seen := map[string]bool{}
	var rec func(i int)
	rec = func(i int) {
		if i < len(gens) {
			for p := 0; p < G.n; p++ {
				if G.det[p] == P.sgn[gens[i]] && G.ord[p] == P.ord[gens[i]] {
					img[i] = uint8(p)
					rec(i + 1)
				}
			}
			return
		}
		m := make([]int, len(X.S))
		for j := range m {
			m[j] = -1
		}
		m[X.sidx[0]] = 0
		l := []int16{0}
		used := map[int]bool{0: true}
		for a := 0; a < len(l); a++ {
			for j, g := range gens {
				h := P.mul[l[a]][g]
				q := int(G.mul[m[X.sidx[l[a]]]][img[j]])
				if m[X.sidx[h]] < 0 {
					if used[q] {
						return
					}
					used[q] = true
					m[X.sidx[h]] = q
					l = append(l, h)
				} else if m[X.sidx[h]] != q {
					return
				}
			}
		}
		// reflections of K go to reflections, the inversion of K to the inversion
		refl := map[int16]bool{}
		for w := 0; w < P.n; w++ {
			for i := 0; i < 3; i++ {
				refl[P.mul[P.rs[i][w]][P.inv[w]]] = true
			}
		}
		for j, s := range X.S {
			if G.det[m[j]] != P.sgn[s] {
				return
			}
			if P.sgn[s] < 0 && P.ord[s] == 2 && (!compat || refl[s]) {
				if refl[s] != (G.tr[m[j]] == 1) {
					return
				}
			}
		}
		best := ""
		for p := 0; p < G.n; p++ {
			b := make([]byte, len(m))
			for j := range m {
				b[j] = G.mul[G.mul[p][m[j]]][G.inv[p]]
			}
			if best == "" || string(b) < best {
				best = string(b)
			}
		}
		if !seen[best] {
			seen[best] = true
			b := []uint8(best)
			T.psi[k] = append(T.psi[k], b)
			var c []uint8
			for p := 0; p < G.n; p++ {
				ok := true
				for j := range b {
					if G.mul[p][b[j]] != G.mul[b[j]][p] {
						ok = false
					}
				}
				if ok {
					c = append(c, uint8(p))
				}
			}
			T.cent[k] = append(T.cent[k], c)
		}
	}
	rec(0)
}

func (T *Tester) glue(key []byte, si int, fo *bufio.Writer) {
	X := T.X
	P := X.P
	T.key, T.si, T.fo = key, si, fo
	T.st.glue++
	T.s3 = X.fromKey(key)
	T.E.s3 = T.s3
	T.aut = T.aut[:0]
	for _, a := range X.aut {
		ok := true
		for x := 0; x < X.n && ok; x++ {
			ok = a[T.s3[x]] == T.s3[a[x]]
		}
		if ok {
			T.aut = append(T.aut, a)
		}
	}
	// generators and gamma(x) = L g R
	T.ng = 0
	T.grep = T.grep[:0]
	T.tok = make([]Tok, X.n)
	done := make([]bool, X.nf)
	sm := func(a, b int16) int16 { return int16(X.sidx[P.mul[X.S[a]][X.S[b]]]) }
	si1 := func(a int16) int16 { return int16(X.sidx[P.inv[X.S[a]]]) }
	id := int16(X.sidx[0])
	for f := 0; f < X.nf; f++ {
		if done[f] {
			continue
		}
		x0 := X.fch[f][0]
		done[f] = true
		done[X.face[T.s3[x0]]] = true
		set := map[int16]bool{x0: true}
		T.tok[x0] = Tok{0, int8(T.ng), false, id, id}
		for _, x := range X.fch[f] {
			for i := 0; i < 2; i++ {
				y := X.s[i][x]
				if !set[y] {
					set[y] = true
					s := int16(X.sidx[X.sig[i][x]])
					s2 := int16(X.sidx[X.sig[i][T.s3[x]]])
					T.tok[y] = Tok{0, int8(T.ng), false, sm(si1(s), T.tok[x].l), sm(T.tok[x].r, s2)}
				}
			}
		}
		if X.face[T.s3[x0]] != int16(f) {
			for _, x := range X.fch[f] {
				t := T.tok[x]
				T.tok[T.s3[x]] = Tok{0, t.gen, true, si1(t.r), si1(t.l)}
			}
		}
		T.grep = append(T.grep, x0)
		T.ng++
	}
	// edge classes under s0, s2, s3
	T.ec = make([]int16, X.n)
	T.vc = make([]int16, X.n)
	for i := range T.ec {
		T.ec[i], T.vc[i] = -1, -1
	}
	T.ne, T.nv = 0, 0
	T.er, T.erep, T.word, T.vsz, T.vrep = nil, nil, nil, nil, nil
	for x0 := 0; x0 < X.n; x0++ {
		if T.ec[x0] < 0 {
			l := []int16{int16(x0)}
			T.ec[x0] = int16(T.ne)
			for i := 0; i < len(l); i++ {
				for _, y := range []int16{X.s[0][l[i]], X.s[2][l[i]], T.s3[l[i]]} {
					if T.ec[y] < 0 {
						T.ec[y] = int16(T.ne)
						l = append(l, y)
					}
				}
			}
			var w []Tok
			r := 0
			y := int16(x0)
			for {
				w = append(w, Tok{int16(X.sidx[X.sig[2][y]]), -1, false, 0, 0})
				y = X.s[2][y]
				w = append(w, T.tok[y])
				y = T.s3[y]
				r++
				if y == int16(x0) {
					break
				}
			}
			T.er = append(T.er, r)
			T.erep = append(T.erep, int16(x0))
			T.word = append(T.word, w)
			T.ne++
		}
		if T.vc[x0] < 0 {
			l := []int16{int16(x0)}
			T.vc[x0] = int16(T.nv)
			for i := 0; i < len(l); i++ {
				for _, y := range []int16{X.s[1][l[i]], X.s[2][l[i]], T.s3[l[i]]} {
					if T.vc[y] < 0 {
						T.vc[y] = int16(T.nv)
						l = append(l, y)
					}
				}
			}
			T.vsz = append(T.vsz, len(l))
			T.vrep = append(T.vrep, int16(x0))
			T.nv++
		}
	}
	T.useLemma = false
	if lemma23 && T.strict && !X.refl {
		for x, y := range T.s3 {
			if int(y) == x {
				T.useLemma = true
			}
		}
	}
	T.compact()
	T.fastInit()
	T.dcache = map[[2]int][][]bool{}
	T.orders()
}

// all vectors of rotation orders v with every vertex sum in {4/n}
func (T *Tester) orders() {
	X := T.X
	cnt := make([][]float64, T.ne)
	for e := range cnt {
		cnt[e] = make([]float64, T.nv)
	}
	for x := 0; x < X.n; x++ {
		cnt[T.ec[x]][T.vc[x]]++
	}
	T.v = make([]int, T.ne)
	T.vn = make([]int, T.nv)
	sum := make([]float64, T.nv)
	base := 1/float64(X.P.q) - 0.5
	least := func(r int) int {
		for _, v := range vals {
			if v*r >= 3 {
				return v
			}
		}
		panic("least")
	}
	for j := range sum {
		sum[j] = base * float64(T.vsz[j])
	}
	for e := range T.v {
		for j := range sum {
			sum[j] += cnt[e][j] / float64(least(T.er[e])*T.er[e])
		}
	}
	T.cnt = cnt
	T.lazy = make([]bool, T.ne)
	T.lknown = make([]bool, T.ne)
	T.vlazy = make([]bool, T.nv)
	T.atE = make([][]int, T.ne)
	T.atV = make([][]int, T.nv)
	T.nlazy = 0
	for e := range T.v {
		y := T.erep[e]
		path := false
		for i := 0; i < T.er[e]; i++ {
			z := X.s[2][y]
			w := T.s3[z]
			path = path || z == y || w == z
			y = w
		}
		if (path && T.er[e] <= 4) || T.er[e] <= 2 {
			T.lazy[e] = true
			T.nlazy++
		}
		for j := 0; j < T.nv; j++ {
			if cnt[e][j] > 0 {
				T.atE[e] = append(T.atE[e], j)
				T.atV[j] = append(T.atV[j], e)
				T.vlazy[j] = T.vlazy[j] || T.lazy[e]
			}
		}
	}
	T.marks = map[string]*[3]bool{}
	any := false
	lastE := make([]int, T.nv)
	for e := range cnt {
		for j := range lastE {
			if cnt[e][j] > 0 {
				lastE[j] = e
			}
		}
	}
	var okn [50]bool
	for _, n := range []int{1, 2, 3, 4, 6, 8, 12, 16, 24, 48} {
		okn[n] = true
	}
	var rec func(e int)
	rec = func(e int) {
		for j := range sum {
			if sum[j] < 1.0/12-1e-9 {
				return
			}
			if lastE[j] == e-1 && !T.vlazy[j] { // all edges at this vertex orbit have their orders
				if n := 4 / sum[j]; !okn[int(math.Round(n))] || math.Abs(n-math.Round(n)) > 1e-6 {
					return
				}
			}
		}
		if e == T.ne {
			for j := range sum {
				if T.vlazy[j] {
					continue
				}
				n := 4 / sum[j]
				k := int(math.Round(n))
				if math.Abs(n-float64(k)) > 1e-6 {
					return
				}
				switch k {
				case 1, 2, 3, 4, 6, 8, 12, 16, 24, 48:
				default:
					return
				}
				T.vn[j] = k
			}
			if T.nlazy == 0 && !T.goodV() {
				return
			}
			any = true
			T.st.vvec++
			T.symbol()
			return
		}
		r := T.er[e]
		l0 := least(r)
		if T.lazy[e] {
			T.v[e] = 0
			rec(e + 1)
			return
		}
		for _, v := range vals {
			if v < l0 {
				continue
			}
			T.v[e] = v
			for j := range sum {
				sum[j] += cnt[e][j] * (1/float64(v*r) - 1/float64(l0*r))
			}
			rec(e + 1)
			for j := range sum {
				sum[j] -= cnt[e][j] * (1/float64(v*r) - 1/float64(l0*r))
			}
		}
	}
	rec(0)
	if !any {
		T.st.noV++
	}
	for _, m := range T.marks {
		if m[0] {
			T.st.homsym++
		}
		if m[1] {
			T.st.survsym++
		}
		if m[2] {
			T.st.flatSym++
		}
	}
}

// corner rule, and one of each class of order vectors under the stabilizer of the gluing
func (T *Tester) goodV() bool {
	if T.strict && T.X.P.q == 3 && T.badCorner() {
		return false
	}
	for _, a := range T.aut {
		c := 0
		for e := 0; e < T.ne && c == 0; e++ {
			w := T.v[T.ec[a[T.erep[e]]]]
			if w < T.v[e] {
				c = -1
			} else if w > T.v[e] {
				c = 1
			}
		}
		if c < 0 {
			return false
		}
	}
	return true
}

// the order of the lazy edge e has just been found: test the vertices at e
func (T *Tester) lazyOK(e int16, o int) bool {
	if o == 5 || o*T.er[e] < 3 {
		return false
	}
	T.v[e] = o
	T.lknown[e] = true
	for _, j := range T.atE[e] {
		sum := (1/float64(T.X.P.q) - 0.5) * float64(T.vsz[j])
		all := true
		for _, d := range T.atV[j] {
			v := T.v[d]
			if T.lazy[d] && !T.lknown[d] {
				all = false
				v = (T.er[d] + 2) / T.er[d]
				if T.er[d] >= 3 {
					v = 1
				}
			}
			sum += T.cnt[d][j] / float64(v*T.er[d])
		}
		if sum < 1.0/12-1e-9 {
			return false
		}
		if all {
			n := 4 / sum
			k := int(math.Round(n))
			if math.Abs(n-float64(k)) > 1e-6 {
				return false
			}
			switch k {
			case 1, 2, 3, 4, 6, 8, 12, 16, 24, 48:
			default:
				return false
			}
			T.vn[j] = k
		}
	}
	return true
}

func (T *Tester) mark(i int) {
	b := make([]byte, T.ne)
	for e, v := range T.v {
		b[e] = byte(v)
	}
	m := T.marks[string(b)]
	if m == nil {
		m = new([3]bool)
		T.marks[string(b)] = m
	}
	m[i] = true
}

func (T *Tester) badCorner() bool {
	X := T.X
	d := func(x int16) int { return T.v[T.ec[x]] * T.er[T.ec[x]] }
	for x := 0; x < X.n; x++ {
		k := 0
		for _, y := range []int16{int16(x), T.E.c1[x], T.E.c2[x]} {
			if d(y) == 3 {
				k++
			}
		}
		if k == 2 {
			return true
		}
	}
	return false
}

func (T *Tester) symbol() {
	T.st.vsym++
	if len(T.X.S) == 1 && !compat && (T.homDim(2) > 6 || T.homDim(3) > 4) {
		T.st.many++
		return
	}
	for k, G := range groups {
		if T.useLemma && k == 0 || !T.useLemma && k == 2 {
			continue // with the mirror lemma: D4h and D6h, otherwise Oh and D6h
		}
		T.k = k
		for pi := range T.psi[k] {
			T.ps = T.psi[k][pi]
			if d, ok := T.dcache[[2]int{k, pi}]; ok {
				if d == nil {
					continue
				}
				T.dom = d
			} else if T.domains(G) {
				T.dcache[[2]int{k, pi}] = T.dom
			} else {
				T.dcache[[2]int{k, pi}] = nil
				continue
			}
			T.a = make([]int, T.ng)
			for i := range T.a {
				T.a[i] = -1
			}
			T.solve(G, T.cent[k][pi], true)
		}
	}
}

func (T *Tester) tval(G *PG, t Tok, g uint8) uint8 {
	if t.inv {
		g = G.inv[g]
	}
	return G.mul[G.mul[T.ps[t.l]][g]][T.ps[t.r]]
}

// admissible values of every generator: orientation, stabilizer of the face, mirrors
func (T *Tester) domains(G *PG) bool {
	X := T.X
	T.dom = make([][]bool, T.ng)
	for j := 0; j < T.ng; j++ {
		T.dom[j] = make([]bool, G.n)
		x0 := T.grep[j]
		f := X.face[x0]
		want := -X.sgn[x0] * X.sgn[T.s3[x0]]
		self := X.face[T.s3[x0]] == f
		some := false
		for p := 0; p < G.n; p++ {
			if G.det[p] != want {
				continue
			}
			ok := true
			for _, x := range X.fch[f] {
				g := T.tval(G, T.tok[x], uint8(p))
				xp := T.s3[x]
				for i := 0; i < 2 && ok; i++ {
					// gamma(x s_i) = sig(x,i)^-1 gamma(x) sig(x',i)
					s := T.ps[X.sidx[X.sig[i][x]]]
					s2 := T.ps[X.sidx[X.sig[i][xp]]]
					ok = T.tval(G, T.tok[X.s[i][x]], uint8(p)) == G.mul[G.mul[G.inv[s]][g]][s2]
				}
				if ok && self {
					ok = G.mul[g][T.tval(G, T.tok[xp], uint8(p))] == 0
					if ok && xp == x {
						ok = G.tr[g] == 1
					}
				}
				if !ok {
					break
				}
			}
			if ok {
				T.dom[j][p] = true
				some = true
			}
		}
		if !some {
			return false
		}
	}
	return true
}

// compact relators: s0 g1 s1 g2 ... gr sr with s_i in S
type Rel struct {
	s   []int16 // r + 1 entries, index in S
	g   []int8
	inv []bool
	vi  []uint8 // 2g or 2g+1 (inverse)
}

func (T *Tester) compact() {
	X, P := T.X, T.X.P
	sm := func(a, b int16) int16 { return int16(X.sidx[P.mul[X.S[a]][X.S[b]]]) }
	T.rel = T.rel[:0]
	T.gin = make([][]int16, T.ng)
	T.occ = make([][]int16, T.ne)
	for e, w := range T.word {
		var R Rel
		cur := int16(X.sidx[0])
		T.occ[e] = make([]int16, T.ng)
		for _, t := range w {
			if t.gen < 0 {
				cur = sm(cur, t.s)
				continue
			}
			R.s = append(R.s, sm(cur, t.l))
			R.g = append(R.g, t.gen)
			R.inv = append(R.inv, t.inv)
			vi := uint8(2 * t.gen)
			if t.inv {
				vi++
			}
			R.vi = append(R.vi, vi)
			cur = t.r
			if T.occ[e][t.gen] == 0 {
				T.gin[t.gen] = append(T.gin[t.gen], int16(e))
			}
			T.occ[e][t.gen]++
		}
		R.s = append(R.s, cur)
		T.rel = append(T.rel, R)
	}
}

func (T *Tester) solve(G *PG, cent []uint8, first bool) {
	T.cst = T.cst[:0]
	for _, R := range T.rel {
		c := make([]uint8, len(R.s))
		for i, s := range R.s {
			c[i] = T.ps[s]
		}
		T.cst = append(T.cst, c)
	}
	T.unk = make([]int16, T.ne)
	for e := range T.rel {
		T.unk[e] = int16(len(T.rel[e].g))
	}
	T.trail = T.trail[:0]
	T.queue = T.queue[:0]
	for e := 0; e < T.ne; e++ {
		if T.unk[e] == 1 && T.v[e] == 1 {
			T.queue = append(T.queue, int16(e))
		}
	}
	T.branch(G, cent, first)
}

func (T *Tester) assign(j int, p int) {
	T.a[j] = p
	T.fa.val[2*j] = uint8(p)
	T.fa.val[2*j+1] = groups[T.k].inv[p]
	T.trail = append(T.trail, int8(j))
	for _, e := range T.gin[j] {
		T.unk[e] -= T.occ[e][j]
		if T.unk[e] == 0 || (T.unk[e] == 1 && T.v[e] == 1) {
			T.queue = append(T.queue, e)
		}
	}
}

func (T *Tester) back(n int) {
	for len(T.trail) > n {
		j := T.trail[len(T.trail)-1]
		T.trail = T.trail[:len(T.trail)-1]
		T.a[j] = -1
		for _, e := range T.gin[j] {
			T.unk[e] += T.occ[e][j]
			if T.lazy[e] {
				T.lknown[e] = false
				T.v[e] = 0
			}
		}
	}
	T.queue = T.queue[:0]
}

// unit propagation; false on a contradiction
func (T *Tester) propagate(G *PG) bool {
	if T.fa.on {
		return T.propagate1(G)
	}
	for len(T.queue) > 0 {
		e := T.queue[len(T.queue)-1]
		T.queue = T.queue[:len(T.queue)-1]
		R := &T.rel[e]
		c := T.cst[e]
		if T.unk[e] == 0 {
			q := c[0]
			for i, g := range R.g {
				p := uint8(T.a[g])
				if R.inv[i] {
					p = G.inv[p]
				}
				q = G.mul[G.mul[q][p]][c[i+1]]
			}
			if T.lazy[e] {
				if !T.lazyOK(e, G.ord[q]) {
					return false
				}
				continue
			}
			if G.ord[q] != T.v[e] {
				return false
			}
			continue
		}
		if T.unk[e] != 1 {
			continue
		}
		pre, post := c[0], uint8(0)
		pos := -1
		for i, g := range R.g {
			if T.a[g] < 0 {
				pos = i
				post = c[i+1]
				continue
			}
			p := uint8(T.a[g])
			if R.inv[i] {
				p = G.inv[p]
			}
			if pos < 0 {
				pre = G.mul[G.mul[pre][p]][c[i+1]]
			} else {
				post = G.mul[G.mul[post][p]][c[i+1]]
			}
		}
		g := G.mul[G.inv[pre]][G.inv[post]]
		if R.inv[pos] {
			g = G.inv[g]
		}
		if !T.dom[R.g[pos]][g] {
			return false
		}
		T.assign(int(R.g[pos]), int(g))
	}
	return true
}

func (T *Tester) branch(G *PG, cent []uint8, first bool) {
	n := len(T.trail)
	if !T.propagate(G) {
		T.back(n)
		return
	}
	// next generator: in the relator with the fewest unknown places, order 1 preferred
	bg, bs := -1, int16(math.MaxInt16)
	for e := 0; e < T.ne; e++ {
		u := T.unk[e]
		if u == 0 {
			continue
		}
		sc := u * 4
		if T.v[e] != 1 {
			sc += 2
		}
		if sc < bs {
			for _, g := range T.rel[e].g {
				if T.a[g] < 0 {
					bs, bg = sc, int(g)
					break
				}
			}
		}
	}
	if bg < 0 {
		for j := range T.a {
			if T.a[j] < 0 {
				bg = j
			}
		}
	}
	if bg < 0 {
		T.full(G)
		T.back(n)
		return
	}
	// elements that commute with everything assigned so far: values of the next generator are taken up to
	// conjugation by them
	if len(cent) > 2 {
		var d []uint8
		for _, c := range cent {
			ok := true
			for _, j := range T.trail {
				if p := T.a[j]; G.mul[p][c] != G.mul[c][p] {
					ok = false
					break
				}
			}
			if ok {
				d = append(d, c)
			}
		}
		cent = d
	}
	first = len(cent) > 2
	var tried [48]bool
	m := len(T.trail)
	for p := 0; p < G.n; p++ {
		if !T.dom[bg][p] || tried[p] {
			continue
		}
		if first {
			for _, c := range cent {
				tried[G.mul[G.mul[c][p]][G.inv[c]]] = true
			}
		}
		T.assign(bg, p)
		T.branch(G, cent, false)
		T.back(m)
	}
	T.back(n)
}

func (T *Tester) lab(G *PG, i int, x int16) uint8 { // label e(x,i)
	if i == 3 {
		return T.gm[x]
	}
	return T.ps[T.X.sidx[T.X.sig[i][x]]]
}

func (T *Tester) nb(i int, x int16) int16 {
	if i == 3 {
		return T.s3[x]
	}
	return T.X.s[i][x]
}

// a complete homomorphism: links, then the affine test
func (T *Tester) full(G *PG) {
	X := T.X
	if T.nlazy > 0 && !T.goodV() {
		return
	}
	if T.fa.on && T.fullFast(G) {
		return
	}
	for x := range T.gm {
		T.gm[x] = T.tval(G, T.tok[x], uint8(T.a[T.tok[x].gen]))
	}
	T.states = T.states[:0]
	if T.lbS == nil || &T.ps[0] != T.lbS {
		T.lbS = &T.ps[0]
		for k := 1; k < 3; k++ {
			T.lb[k] = make([]uint8, X.n)
			for x := range T.lb[k] {
				T.lb[k][x] = T.lab(G, k, int16(x))
			}
		}
	}
	lb := [4][]uint8{nil, T.lb[1], T.lb[2], T.gm}
	nbr := [4][]int16{nil, X.s[1], X.s[2], T.s3}
	for j := 0; j < T.nv; j++ {
		T.stamp++
		lim := T.vsz[j] * T.vn[j]
		l := make([]State, 0, lim)
		l = append(l, State{T.vrep[j], 0})
		T.seen[int(T.vrep[j])*48] = T.stamp
		for i := 0; i < len(l); i++ {
			row := &G.mul[l[i].p]
			for k := 1; k < 4; k++ {
				y := nbr[k][l[i].x]
				q := row[lb[k][l[i].x]]
				u := int(y)*48 + int(q)
				if T.seen[u] != T.stamp {
					if len(l) == lim {
						return
					}
					T.seen[u] = T.stamp
					l = append(l, State{y, q})
				}
			}
		}
		if len(l) != lim {
			return
		}
		T.states = append(T.states, l)
	}
	if T.strict && !late {
		for j := range T.states {
			if !T.simplicial(G, T.states[j]) {
				return
			}
		}
	}
	// image group
	var in [48]bool
	in[0] = true
	img := []uint8{0}
	var gens []uint8
	for _, p := range T.ps {
		gens = append(gens, p)
	}
	for _, p := range T.a {
		gens = append(gens, uint8(p))
	}
	six := false
	for i := 0; i < len(img); i++ {
		six = six || G.six[img[i]]
		for _, g := range gens {
			q := G.mul[img[i]][g]
			if !in[q] {
				in[q] = true
				img = append(img, q)
			}
		}
	}
	if T.k == 1 && !six && !T.useLemma {
		return // this class of point groups is met in Oh
	}
	if T.useLemma {
		if T.k == 1 {
			three := false
			for _, p := range img {
				three = three || G.ord[p] == 3
			}
			if !three {
				return // met in D4h
			}
		}
		if !T.mirrorRules(G, img) { // Lemma 8.5(b): normals of rank at most 2
			return
		}
	}
	if compat && !T.mirrorRules(G, img) {
		return
	}
	T.st.homs++
	T.mark(0)
	if T.verb > 2 {
		fmt.Println("   hom", hex.EncodeToString(T.key), T.v, G.name, T.a, len(img))
	}
	if T.affineSafe(G, img) {
		if T.strict && late { // the link test only for what is left
			for j := range T.states {
				if !T.simplicial(G, T.states[j]) {
					T.st.rLink++
					return
				}
			}
		}
		T.st.surv++
		T.mark(1)
		left := kernelTest(T, G, img)
		if left && useQuot {
			if q := T.nonabelian(G); q != "" {
				fmt.Printf("%x v=%v %s |P|=%d a=%v: ker phi is not abelian: %s\n", T.key, T.v, G.name, len(img), T.a, q)
				left = false
			}
		}
		if left {
			T.mark(2)
		} else {
			T.st.hK++
		}
		if T.fo != nil {
			fmt.Fprintf(T.fo, "%d %s v=%v %s |P|=%d a=%v psi=%v left=%v\n", T.si, hex.EncodeToString(T.key), T.v, G.name, len(img), T.a, T.ps, left)
		}
	}
	_ = X
}

// the link of a vertex (list of all its chambers) has no loop and no double edge
func (T *Tester) simplicial(G *PG, l []State) bool {
	id := make(map[int]int, len(l))
	for i, s := range l {
		id[int(s.x)*48+int(s.p)] = i
	}
	nx := make([][3]int32, len(l))
	for i, s := range l {
		for k := 1; k < 4; k++ {
			nx[i][k-1] = int32(id[int(T.nb(k, s.x))*48+int(G.mul[s.p][T.lab(G, k, s.x)])])
		}
	}
	comp := func(a, b int) []int32 {
		c := make([]int32, len(l))
		for i := range c {
			c[i] = -1
		}
		n := int32(0)
		for i := range c {
			if c[i] >= 0 {
				continue
			}
			c[i] = n
			q := []int32{int32(i)}
			for len(q) > 0 {
				x := q[len(q)-1]
				q = q[:len(q)-1]
				for _, k := range []int{a, b} {
					y := nx[x][k]
					if c[y] < 0 {
						c[y] = n
						q = append(q, y)
					}
				}
			}
			n++
		}
		return c
	}
	ve := comp(1, 2) // s2, s3: edges of the tiling = vertices of the link
	ed := comp(0, 2) // s1, s3: faces of the tiling = edges of the link
	mp := make(map[[2]int32]int32, len(l))
	for i := range l {
		a, b := ve[i], ve[nx[i][0]]
		if a == b {
			return false
		}
		if a > b {
			a, b = b, a
		}
		if e, ok := mp[[2]int32{a, b}]; ok {
			if e != ed[i] {
				return false
			}
		} else {
			mp[[2]int32{a, b}] = ed[i]
		}
	}
	return true
}

// ---------- affine test ----------

const MP = uint64(1)<<61 - 1

func madd(a, b uint64) uint64 {
	c := a + b
	if c >= MP {
		c -= MP
	}
	return c
}
func msub(a, b uint64) uint64 { return madd(a, MP-b) }
func mmul(a, b uint64) uint64 {
	hi, lo := bits.Mul64(a, b)
	c := (lo & MP) + (lo>>61 | hi<<3)
	for c >= MP {
		c -= MP
	}
	return c
}
func mpow(a, e uint64) uint64 {
	r := uint64(1)
	for ; e > 0; e >>= 1 {
		if e&1 == 1 {
			r = mmul(r, a)
		}
		a = mmul(a, a)
	}
	return r
}
func mof(a int64) uint64 {
	if a < 0 {
		return MP - uint64(-a)%MP
	}
	return uint64(a) % MP
}

func gcd(a, b int64) int64 {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func chk(a int64) {
	if a > 1<<31 || a < -(1<<31) {
		panic("overflow")
	}
}

// integer basis of the kernel of the rows, exact
func nullspace(rows [][]int64, nc int) [][]int64 {
	piv := []int{}
	rk := 0
	for c := 0; c < nc && rk < len(rows); c++ {
		b := -1
		for i := rk; i < len(rows); i++ {
			if rows[i][c] != 0 && (b < 0 || abs(rows[i][c]) < abs(rows[b][c])) {
				b = i
			}
		}
		if b < 0 {
			continue
		}
		rows[rk], rows[b] = rows[b], rows[rk]
		p := rows[rk]
		for i := range rows {
			if i == rk || rows[i][c] == 0 {
				continue
			}
			g := gcd(p[c], rows[i][c])
			m1, m2 := p[c]/g, rows[i][c]/g
			var h int64
			for j := range p {
				rows[i][j] = rows[i][j]*m1 - p[j]*m2
				h = gcd(h, rows[i][j])
			}
			if h > 1 {
				for j := range p {
					rows[i][j] /= h
				}
			}
			for j := range p {
				chk(rows[i][j])
			}
		}
		piv = append(piv, c)
		rk++
	}
	isp := make([]int, nc)
	for i := range isp {
		isp[i] = -1
	}
	for i, c := range piv {
		isp[c] = i
	}
	var out [][]int64
	for f := 0; f < nc; f++ {
		if isp[f] >= 0 {
			continue
		}
		l := int64(1)
		for i, c := range piv {
			if rows[i][f] != 0 {
				q := abs(rows[i][c]) / gcd(rows[i][c], rows[i][f])
				l = l / gcd(l, q) * q
				chk(l)
			}
		}
		v := make([]int64, nc)
		v[f] = l
		for i, c := range piv {
			v[c] = -rows[i][f] * l / rows[i][c]
			chk(v[c])
		}
		out = append(out, v)
	}
	return out
}

func abs(a int64) int64 {
	if a < 0 {
		return -a
	}
	return a
}

type Form [3][60]int64 // linear form in the translation parts

func (T *Tester) affine(G *PG, img []uint8) bool {
	X := T.X
	nc := 3 * T.ng
	// translation part of gamma(x) as a linear form
	tf := make([]Mat, X.n) // t(x) = tf[x] * t_gen
	for x := range tf {
		t := T.tok[x]
		if !t.inv {
			tf[x] = G.m[T.ps[t.l]]
		} else {
			// gamma(x) = gamma(x')^-1, translation -A(x')^-1 t(x') = -A(x) t(x')
			xp := T.s3[x]
			tf[x] = mm(G.m[T.gm[x]], G.m[T.ps[T.tok[xp].l]])
			for i := range tf[x] {
				for j := range tf[x][i] {
					tf[x][i][j] = -tf[x][i][j]
				}
			}
		}
	}
	var rows [][]int64
	addm := func(m Mat, g int) {
		for i := 0; i < 3; i++ {
			if m[i] == [3]int64{} {
				continue
			}
			r := make([]int64, nc)
			copy(r[3*g:], m[i][:])
			rows = append(rows, r)
		}
	}
	for x := 0; x < X.n; x++ {
		t := T.tok[x]
		if t.inv {
			continue
		}
		for i := 0; i < 2; i++ {
			y := X.s[i][x]
			m := mm(G.m[G.inv[T.lab(G, i, int16(x))]], tf[x])
			for a := range m {
				for b := range m[a] {
					m[a][b] -= tf[y][a][b]
				}
			}
			if len(X.S) > 1 {
				addm(m, int(t.gen))
			}
		}
		xp := T.s3[x]
		if !T.tok[xp].inv { // face glued to itself
			m := mm(G.m[T.gm[x]], tf[xp])
			for a := range m {
				for b := range m[a] {
					m[a][b] += tf[x][a][b]
				}
			}
			addm(m, int(t.gen))
		}
	}
	var fs, fp, en int64
	for _, p := range T.ps {
		fs += G.tr[p]
	}
	fs /= int64(len(T.ps))
	for _, p := range img {
		fp += G.tr[p]
		en += G.tr[p] * G.tr[p]
	}
	fp /= int64(len(img))
	en /= int64(len(img))
	// the rank modulo a prime is at most the rational rank: once it exceeds this bound, H^1 is too small
	maxrk := nc - int(en+fs-fp)
	I := newInc(nc)
	for _, r := range rows {
		I.add(r)
	}
	for e := 0; e < T.ne; e++ {
		var F Form
		A := uint8(0)
		y := T.erep[e]
		for i := 0; i < T.er[e]; i++ {
			A = G.mul[A][T.lab(G, 2, y)]
			y = X.s[2][y]
			m := mm(G.m[A], tf[y])
			g := 3 * int(T.tok[y].gen)
			for a := 0; a < 3; a++ {
				for b := 0; b < 3; b++ {
					F[a][g+b] += m[a][b]
				}
			}
			A = G.mul[A][T.gm[y]]
			y = T.s3[y]
		}
		// (1 + H + ... ) F = 0
		var N Mat
		B := uint8(0)
		for i := 0; i < T.v[e]; i++ {
			for a := 0; a < 3; a++ {
				for b := 0; b < 3; b++ {
					N[a][b] += G.m[B][a][b]
				}
			}
			B = G.mul[B][A]
		}
		if B != 0 {
			panic("order")
		}
		for a := 0; a < 3; a++ {
			r := make([]int64, nc)
			nz := false
			for c := range r {
				r[c] = N[a][0]*F[0][c] + N[a][1]*F[1][c] + N[a][2]*F[2][c]
				nz = nz || r[c] != 0
			}
			if nz {
				rows = append(rows, r)
				I.add(r)
			}
		}
		if I.rk > maxrk {
			T.st.rH1small++
			return false
		}
	}
	Z := nullspace(rows, nc)
	h1 := int64(len(Z)) - fs + fp
	if h1 < en {
		T.st.rH1small++
		return false
	}
	if h1 > en {
		T.st.rH1big++
		return false
	}
	if len(Z) == 0 {
		T.st.rRank++
		return false
	}
	c := make([]int64, nc)
	for try := 0; try < 8; try++ {
		for i := range c {
			c[i] = 0
		}
		for _, z := range Z {
			T.rnd ^= T.rnd << 13
			T.rnd ^= T.rnd >> 7
			T.rnd ^= T.rnd << 17
			k := int64(T.rnd%11) - 5
			for i := range c {
				c[i] += k * z[i]
			}
		}
		d := T.lattice(G, img, c)
		if d == 0 {
			continue
		}
		if T.degree(G, img, c, tf, d) {
			return true
		}
		T.st.rVol++
		return false
	}
	// rank below 3 for every cocycle? By isotypic parts, see below
	if T.isotypicBad(G, img, Z) {
		T.st.rRank++
		return false
	}
	panic("rank")
}

// V = sum of its isotypic parts V_i over P. dim H^1(G;V) = dim End_P(V) is known here, so if the parts do not agree
// one by one then dim H^1(G;V_i) > dim End_P(V_i) for some i, impossible for a crystallographic group. The dimension
// of the space of cocycles with values in V_i is the rank of the projected basis; a rank modulo a prime is at most
// the true one, so "larger" is exact. If all parts agree, a general cocycle has a lattice of rank 3.
func (T *Tester) isotypicBad(G *PG, img []uint8, Z [][]int64) bool {
	n := int64(len(img))
	// characters P -> +-1 as signs on img, found from generators
	var in [48]bool
	in[0] = true
	var gens []uint8
	l := []uint8{0}
	for _, p := range img {
		if in[p] {
			continue
		}
		gens = append(gens, p)
		l = []uint8{0}
		in = [48]bool{0: true}
		for i := 0; i < len(l); i++ {
			for _, g := range gens {
				if q := G.mul[l[i]][g]; !in[q] {
					in[q] = true
					l = append(l, q)
				}
			}
		}
	}
	var parts []Mat
	rest := Mat{{n, 0, 0}, {0, n, 0}, {0, 0, n}}
	for m := 0; m < 1<<uint(len(gens)); m++ {
		var chi [48]int64
		chi[0] = 1
		ok := true
		for i := 0; i < len(l); i++ {
			for j, g := range gens {
				q := G.mul[l[i]][g]
				v := chi[l[i]]
				if m>>uint(j)&1 == 1 {
					v = -v
				}
				if chi[q] == 0 {
					chi[q] = v
				} else if chi[q] != v {
					ok = false
				}
			}
		}
		if !ok {
			continue
		}
		var e Mat
		for _, p := range img {
			for a := 0; a < 3; a++ {
				for b := 0; b < 3; b++ {
					e[a][b] += chi[p] * G.m[p][a][b]
				}
			}
		}
		if e != (Mat{}) {
			parts = append(parts, e)
			for a := 0; a < 3; a++ {
				for b := 0; b < 3; b++ {
					rest[a][b] -= e[a][b]
				}
			}
		}
	}
	if rest != (Mat{}) {
		parts = append(parts, rest)
	}
	tr := func(p uint8, e *Mat) int64 { // n * trace of p on the part
		c := mm(G.m[p], *e)
		return c[0][0] + c[1][1] + c[2][2]
	}
	for i := range parts {
		e := &parts[i]
		var fs, fp, en int64
		for _, p := range T.ps {
			fs += tr(p, e)
		}
		for _, p := range img {
			t := tr(p, e) / n
			fp += t
			en += t * t
		}
		fs /= n * int64(len(T.ps))
		fp /= n
		en /= n
		var rows [][]int64
		for _, z := range Z {
			r := make([]int64, len(z))
			for j := 0; j < len(z); j += 3 {
				w := mv(e, [3]int64{z[j], z[j+1], z[j+2]})
				copy(r[j:], w[:])
			}
			rows = append(rows, r)
		}
		if int64(rankSparse(rows, 3*T.ng))-fs+fp > en {
			return true
		}
	}
	return false
}

// determinant of the lattice of translations of the image group, 0 if the rank is below 3
func (T *Tester) lattice(G *PG, img []uint8, c []int64) int64 {
	var tr [48][3]int64
	var has [48]bool
	has[0] = true
	q := []uint8{0}
	type gen struct {
		p uint8
		t [3]int64
	}
	var gs []gen
	for _, p := range T.ps {
		gs = append(gs, gen{p, [3]int64{}})
	}
	for j := 0; j < T.ng; j++ {
		gs = append(gs, gen{uint8(T.a[j]), [3]int64{c[3*j], c[3*j+1], c[3*j+2]}})
	}
	var H [3][3]int64                 // triangular basis
	red := func(v *[3]int64, i int) { // reduce the coordinates i.. of v by the basis
		for j := i; j < 3; j++ {
			if H[j][j] != 0 {
				k := v[j] / H[j][j]
				for l := j; l < 3; l++ {
					v[l] -= k * H[j][l]
				}
			}
		}
	}
	ins := func(v [3]int64) {
		defer func() {
			red(&H[1], 2)
			red(&H[0], 1)
		}()
		for i := 0; i < 3; i++ {
			red(&v, i)
			for v[i] != 0 {
				if H[i][i] == 0 {
					H[i] = v
					return
				}
				k := H[i][i] / v[i]
				for j := i; j < 3; j++ {
					H[i][j], v[j] = v[j], H[i][j]-k*v[j]
					chk(v[j])
				}
				if k == 0 { // plain swap is fine
					continue
				}
			}
		}
	}
	for i := 0; i < len(q); i++ {
		p := q[i]
		for _, g := range gs {
			w := mv(&G.m[p], g.t)
			for a := range w {
				w[a] += tr[p][a]
			}
			r := G.mul[p][g.p]
			if !has[r] {
				has[r] = true
				tr[r] = w
				q = append(q, r)
				continue
			}
			for a := range w {
				w[a] -= tr[r][a]
			}
			// reduce by the current basis to keep the entries small
			ins(w)
		}
	}
	d := H[0][0] * H[1][1]
	chk(d)
	d *= H[2][2]
	return abs(d)
}

// |P| * (six times the signed volume of the tile sum over X) = 6 * deg * lattice determinant; is deg = 1 or -1?
func (T *Tester) degree(G *PG, img []uint8, c []int64, tf []Mat, d int64) bool {
	X := T.X
	tx := make([][3]int64, X.n)
	for x := range tx {
		g := 3 * int(T.tok[x].gen)
		tx[x] = mv(&tf[x], [3]int64{c[g], c[g+1], c[g+2]})
	}
	pos := make([][3]uint64, X.n)
	have := make([]bool, X.n)
	trans := make([][3]int64, X.n*48)
	for j := range T.states {
		l := T.states[j]
		T.stamp++
		T.seen[int(l[0].x)*48+int(l[0].p)] = T.stamp
		trans[int(l[0].x)*48+int(l[0].p)] = [3]int64{}
		var sum [3]int64
		for _, s := range l {
			u := trans[int(s.x)*48+int(s.p)]
			for a := range sum {
				sum[a] += u[a]
			}
			for k := 1; k < 4; k++ {
				y := T.nb(k, s.x)
				q := G.mul[s.p][T.lab(G, k, s.x)]
				w := u
				if k == 3 {
					w = mv(&G.m[s.p], tx[s.x])
					for a := range w {
						w[a] += u[a]
					}
				}
				i := int(y)*48 + int(q)
				if T.seen[i] == T.stamp {
					if trans[i] != w {
						panic("link translation")
					}
				} else {
					T.seen[i] = T.stamp
					trans[i] = w
				}
			}
		}
		ni := mpow(uint64(len(l)), MP-2)
		var v0 [3]uint64
		for a := range v0 {
			v0[a] = mmul(mof(sum[a]), ni)
		}
		for _, s := range l {
			if have[s.x] {
				continue
			}
			have[s.x] = true
			u := trans[int(s.x)*48+int(s.p)]
			var z [3]uint64
			for a := range z {
				z[a] = msub(v0[a], mof(u[a]))
			}
			pos[s.x] = mvm(&G.m[G.inv[s.p]], z)
		}
	}
	var tot uint64
	for x := 0; x < X.n; x++ {
		y := X.s[0][x]
		v := pos[x]
		w := mvm(&G.m[T.lab(G, 0, int16(x))], pos[y])
		t := [3]uint64{mof(tx[x][0]), mof(tx[x][1]), mof(tx[x][2])}
		m := func(a, b int) uint64 { return msub(mmul(v[a], w[b]), mmul(v[b], w[a])) }
		D := madd(madd(mmul(m(1, 2), t[0]), mmul(m(2, 0), t[1])), mmul(m(0, 1), t[2]))
		if X.sgn[x] > 0 {
			tot = madd(tot, D)
		} else {
			tot = msub(tot, D)
		}
	}
	// sum of dets with V' and 2F: D/4 is six times... : det(V,(V+V')/2,F) = det(V,V',t)/4
	lhs := mmul(tot, uint64(len(img)))
	rhs := mmul(mof(d), 24)
	return lhs == rhs || lhs == msub(0, rhs)
}

func mvm(a *Mat, v [3]uint64) (w [3]uint64) {
	for i := 0; i < 3; i++ {
		w[i] = madd(madd(mmul(mof(a[i][0]), v[0]), mmul(mof(a[i][1]), v[1])), mmul(mof(a[i][2]), v[2]))
	}
	return
}

func testFile(X *Sys, si int, in string, from, to int, strict, lemma bool, sec float64, fo *bufio.Writer, verb int, tot *Stats) int {
	f, err := os.Open(in)
	if err != nil {
		panic(err)
	}
	defer f.Close()
	T := newTester(X, strict)
	T.verb = verb
	t0 := time.Now()
	n, m := 0, 0
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		var s int
		var h string
		fmt.Sscan(sc.Text(), &s, &h)
		if s != si {
			continue
		}
		if n >= from && n < to {
			if time.Since(t0).Seconds() > sec {
				fmt.Printf("STOPPED at record %d\n", n)
				break
			}
			k, _ := hex.DecodeString(h)
			t1 := time.Now()
			T.glue(k, si, fo)
			if d := time.Since(t1).Seconds(); d > 5 {
				fmt.Printf("slow record %d %s %.1f s\n", n, h, d)
			}
			m++
		}
		n++
	}
	fmt.Printf("S%d records %d..%d tested %d of %d read, time %.1f\n", si, from, to, m, n, time.Since(t0).Seconds())
	T.st.print()
	tot.add(&T.st)
	return m
}

// an overflow of the 64-bit arithmetic is caught; the homomorphism is then kept as a survivor and counted
func (T *Tester) affineSafe(G *PG, img []uint8) (r bool) {
	defer func() {
		if e := recover(); e != nil {
			if fmt.Sprint(e) != "overflow" {
				panic(e)
			}
			T.st.hard++
			r = true
		}
	}()
	return T.affine(G, img)
}

// rank modulo 2^31 - 1, row by row
type inc struct {
	nc, rk int
	piv    [][]int64
	r      []int64
}

func newInc(nc int) *inc {
	return &inc{nc: nc, piv: make([][]int64, nc), r: make([]int64, nc)}
}

func (I *inc) reset(nc int) {
	if len(I.piv) < nc {
		I.piv = make([][]int64, 60)
		I.r = make([]int64, 60)
	}
	for i := range I.piv {
		I.piv[i] = nil
	}
	I.nc, I.rk = nc, 0
}

func (I *inc) add(row []int64) {
	const p = 1<<31 - 1
	r, nc := I.r, I.nc
	for c, v := range row {
		if v %= p; v < 0 {
			v += p
		}
		r[c] = v
	}
	for c := 0; c < nc; c++ {
		if r[c] == 0 {
			continue
		}
		if I.piv[c] == nil {
			v := invp(r[c], p)
			q := make([]int64, nc)
			for j := c; j < nc; j++ {
				if r[j] != 0 {
					q[j] = r[j] * v % p
				}
			}
			I.piv[c] = q
			I.rk++
			return
		}
		f := p - r[c]
		q := I.piv[c]
		for j := c; j < nc; j++ {
			if q[j] != 0 {
				r[j] = (r[j] + f*q[j]) % p
			}
		}
	}
}

func rankSparse(in [][]int64, nc int) int {
	I := newInc(nc)
	for _, row := range in {
		I.add(row)
	}
	return I.rk
}

// compat (-likefirst): only to explain the different counts of the first program. Then the inversion of the tile may go to a reflection,
// the gluing with all faces on mirrors is dropped, and for S without reflections and some mirror face parts (b)
// and (c) of Lemma 8.5 are used (normals of the mirror faces of rank at most 2, P not cubic).
var compat bool

// late: test the links for loops and double edges only after the affine test (faster; the counts of homomorphisms
// are then those before the link test)
var late bool

// lemma23 (-lemma85bc): parts (b) and (c) of Lemma 8.5: in the strict
// class, S without reflections, some face on a mirror: P preserves a line, so it lies in D4h or D6h up to
// conjugation in GL(3,Q), and the normals of the mirror faces of a tile have rank at most 2.
var lemma23 bool

func (T *Tester) mirrorRules(G *PG, img []uint8) bool {
	X := T.X
	all, some := true, false
	var nor [][3]int64
	for x := 0; x < X.n; x++ {
		if T.s3[x] != int16(x) {
			all = false
			continue
		}
		some = true
		m := G.m[T.gm[x]] // reflection in the frame of t_x: the same frame for all x of the tile
		for i := 0; i < 3; i++ {
			v := [3]int64{-m[0][i], -m[1][i], -m[2][i]}
			v[i]++
			if v != ([3]int64{}) { // column of 1 - m, a multiple of the normal
				nor = append(nor, v)
			}
		}
	}
	if all {
		return false
	}
	if X.refl || !some {
		return true
	}
	c := 0
	for _, p := range img {
		if G.ord[p] == 3 {
			c++
		}
	}
	if c == 8 {
		return false
	}
	for i := range nor {
		for j := 0; j < i; j++ {
			for k := 0; k < j; k++ {
				if det3(nor[i], nor[j], nor[k]) != 0 {
					return false
				}
			}
		}
	}
	return true
}

// dimension of Hom(G, Z/p) for S = 1, or a lower bound if some orders are not known yet (their relator is then
// taken without the power, the strongest possible relation). A crystallographic G has at most 3 + 3 for p = 2 and
// 3 + 1 for p = 3: Hom(L, Z/p) and Hom(P, Z/p).
func (T *Tester) homDim(p int64) int {
	var rows [][]int64
	add := func(ts []Tok, v int64) {
		r := make([]int64, T.ng)
		for _, t := range ts {
			if t.gen < 0 {
				continue
			}
			if t.inv {
				r[t.gen] -= v
			} else {
				r[t.gen] += v
			}
		}
		for i := range r {
			r[i] = (r[i]%p + p) % p
		}
		rows = append(rows, r)
	}
	for e, w := range T.word {
		v := int64(T.v[e])
		if v == 0 {
			v = 1
		}
		add(w, v)
	}
	for j, x := range T.grep {
		if T.X.face[T.s3[x]] == T.X.face[x] {
			add([]Tok{{0, int8(j), false, 0, 0}}, 2)
		}
	}
	return T.ng - rankp(rows, p)
}
