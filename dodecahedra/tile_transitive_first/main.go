// All Delaney-Dress symbols of tile-transitive tilings by one topological polyhedron (tetra, octa, cube, dodeca, icosa) in which every
// edge lies in at least three tiles, for all stabilizers S of a tile, and the exact test whether the group of the symbol is a
// crystallographic group.
//
// usage: tile_transitive_first SOLID CLASSES SECONDS [PREFIX] [options]     enumerate and test (with -list: enumerate only)
//
//	tile_transitive_first test SOLID CLASS LIST PREFIX SECONDS [options]   test the gluings of a list
//	tile_transitive_first presentation SOLID FILE                      groups of the symbols in a file PREFIX-S*.sym
//
// CLASSES: all, one number k, or k-l; the classes S0, S1, ... of stabilizers are ordered by decreasing order.
// Without PREFIX the counts are printed. With PREFIX every finished part of the search is recorded in PREFIX-Sk.tasks, the symbols
// that are not rejected go to PREFIX-Sk.sym, and a run that was stopped by the time limit is continued by the same command.
// The options are explained in options.go.
package main

import (
	"bufio"
	"fmt"
	"math"
	"os"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"time"
)

// ---------------------------------------------------------------- polyhedra

type Poly struct {
	name    string
	nfl     int
	q, deg  int // face size, vertex degree
	s       [3][]int
	pos     [][3]float64 // vertex coordinates (used only to build the flags)
	fv, fw  []int        // vertex, other end of the edge
	ff      []int        // face
	nf, nv  int
	auts    [][]int
	inv     []int
	autMul  [][]int
	autOrd  []int
	autRot  []bool
	autRefl []bool
}

func dist(a, b [3]float64) float64 {
	return math.Sqrt((a[0]-b[0])*(a[0]-b[0]) + (a[1]-b[1])*(a[1]-b[1]) + (a[2]-b[2])*(a[2]-b[2]))
}

func build(name string) *Poly {
	phi := (1 + math.Sqrt(5)) / 2
	var v [][3]float64
	cube := func(all bool) {
		for i := 0; i < 8; i++ {
			a, b, c := i&1, i>>1&1, i>>2&1
			if all || (a+b+c)%2 == 0 {
				v = append(v, [3]float64{float64(a)*2 - 1, float64(b)*2 - 1, float64(c)*2 - 1})
			}
		}
	}
	switch name {
	case "tetra":
		cube(false)
	case "cube":
		cube(true)
	case "octa":
		for i := 0; i < 3; i++ {
			for _, s := range []float64{-1, 1} {
				x := [3]float64{}
				x[i] = s
				v = append(v, x)
			}
		}
	case "dodeca":
		cube(true)
		for i := 0; i < 4; i++ {
			a, b := (float64(i&1)*2-1)/phi, (float64(i>>1&1)*2-1)*phi
			v = append(v, [3]float64{0, a, b}, [3]float64{a, b, 0}, [3]float64{b, 0, a})
		}
	case "icosa":
		for i := 0; i < 4; i++ {
			a, b := (float64(i&1)*2 - 1), (float64(i>>1&1)*2-1)*phi
			v = append(v, [3]float64{0, a, b}, [3]float64{a, b, 0}, [3]float64{b, 0, a})
		}
	default:
		panic("unknown solid")
	}
	n := len(v)
	mn := 1e9
	for i := range v {
		for j := 0; j < i; j++ {
			mn = math.Min(mn, dist(v[i], v[j]))
		}
	}
	adj := func(i, j int) bool { return i != j && dist(v[i], v[j]) < mn+1e-6 }
	faces := map[string][]int{}
	for b := 0; b < n; b++ {
		for a := 0; a < n; a++ {
			for c := 0; c < a; c++ {
				if !adj(a, b) || !adj(c, b) {
					continue
				}
				u := [3]float64{v[a][0] - v[b][0], v[a][1] - v[b][1], v[a][2] - v[b][2]}
				w := [3]float64{v[c][0] - v[b][0], v[c][1] - v[b][1], v[c][2] - v[b][2]}
				nn := [3]float64{u[1]*w[2] - u[2]*w[1], u[2]*w[0] - u[0]*w[2], u[0]*w[1] - u[1]*w[0]}
				d := nn[0]*v[b][0] + nn[1]*v[b][1] + nn[2]*v[b][2]
				ps, ng := false, false
				var on []int
				for i := range v {
					e := nn[0]*v[i][0] + nn[1]*v[i][1] + nn[2]*v[i][2] - d
					if e > 1e-6 {
						ps = true
					} else if e < -1e-6 {
						ng = true
					} else {
						on = append(on, i)
					}
				}
				if ps && ng {
					continue
				}
				faces[fmt.Sprint(on)] = on
			}
		}
	}
	keys := []string{}
	for k := range faces {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	type fl struct{ v, w, f int }
	var F []fl
	id := map[fl]int{}
	for fi, k := range keys {
		for _, a := range faces[k] {
			for _, b := range faces[k] {
				if adj(a, b) {
					id[fl{a, b, fi}] = len(F)
					F = append(F, fl{a, b, fi})
				}
			}
		}
	}
	p := &Poly{name: name, nfl: len(F), pos: v, nf: len(keys), nv: n}
	for i := 0; i < 3; i++ {
		p.s[i] = make([]int, len(F))
	}
	for i, x := range F {
		p.fv = append(p.fv, x.v)
		p.fw = append(p.fw, x.w)
		p.ff = append(p.ff, x.f)
		p.s[0][i] = id[fl{x.w, x.v, x.f}]
		for _, c := range faces[keys[x.f]] {
			if c != x.w && adj(x.v, c) {
				p.s[1][i] = id[fl{x.v, c, x.f}]
			}
		}
		for g := range keys {
			if g != x.f {
				if j, ok := id[fl{x.v, x.w, g}]; ok {
					p.s[2][i] = j
				}
			}
		}
	}
	p.q = len(faces[keys[0]])
	p.deg = p.nfl / 2 / n
	// automorphisms = bijections commuting with s0,s1,s2; determined by the image of flag 0
	p.auts = automorphisms(p.s[:], p.nfl)
	if len(p.auts) != p.nfl {
		panic("not flag transitive")
	}
	idx := map[int]int{}
	for i, a := range p.auts {
		idx[a[0]] = i
	}
	na := len(p.auts)
	p.autMul = make([][]int, na)
	p.inv = make([]int, na)
	for i := range p.auts {
		p.autMul[i] = make([]int, na)
		for j := range p.auts {
			k := idx[p.auts[i][p.auts[j][0]]] // i after j
			p.autMul[i][j] = k
			if p.auts[k][0] == 0 {
				p.inv[i] = j
			}
		}
	}
	// parity of flags
	par := make([]int, p.nfl)
	for i := range par {
		par[i] = -1
	}
	par[0] = 0
	st := []int{0}
	for i := 0; i < len(st); i++ {
		for k := 0; k < 3; k++ {
			z := p.s[k][st[i]]
			if par[z] < 0 {
				par[z] = 1 - par[st[i]]
				st = append(st, z)
			}
		}
	}
	p.autOrd = make([]int, na)
	p.autRot = make([]bool, na)
	for i := range p.auts {
		o, k := 1, i
		for p.auts[k][0] != 0 {
			k = p.autMul[i][k]
			o++
		}
		p.autOrd[i] = o
		p.autRot[i] = par[p.auts[i][0]] == 0
	}
	return p
}

func automorphisms(s [][]int, n int) [][]int {
	var R [][]int
	for t := 0; t < n; t++ {
		m := make([]int, n)
		for i := range m {
			m[i] = -1
		}
		m[0] = t
		st := []int{0}
		ok := true
		for i := 0; i < len(st) && ok; i++ {
			x := st[i]
			for k := range s {
				y, z := s[k][x], s[k][m[x]]
				if m[y] < 0 {
					m[y] = z
					st = append(st, y)
				} else if m[y] != z {
					ok = false
					break
				}
			}
		}
		if !ok || len(st) != n {
			continue
		}
		seen := make([]bool, n)
		for _, z := range m {
			if seen[z] {
				ok = false
			}
			seen[z] = true
		}
		if ok {
			R = append(R, m)
		}
	}
	return R
}

// subgroups of the automorphism group up to conjugacy, without rotations (or rotation parts) of order 5
func (p *Poly) subgroups() [][]int {
	na := len(p.auts)
	key := func(g []int) string {
		b := make([]byte, na)
		for _, x := range g {
			b[x] = 1
		}
		return string(b)
	}
	id := 0
	for i := range p.auts {
		if p.auts[i][0] == 0 {
			id = i
		}
	}
	clos := func(g []int, x int) []int {
		in := make([]bool, na)
		var L []int
		add := func(a int) {
			if !in[a] {
				in[a] = true
				L = append(L, a)
			}
		}
		for _, a := range g {
			add(a)
		}
		add(x)
		gens := append(append([]int{}, g...), x)
		for i := 0; i < len(L); i++ {
			for _, a := range gens {
				add(p.autMul[L[i]][a])
			}
		}
		sort.Ints(L)
		return L
	}
	all := map[string][]int{}
	st := [][]int{{id}}
	all[key(st[0])] = st[0]
	for i := 0; i < len(st); i++ {
		for x := 0; x < na; x++ {
			if p.autOrd[x]%5 == 0 {
				continue
			}
			h := clos(st[i], x)
			bad := false
			for _, y := range h {
				if p.autOrd[y]%5 == 0 {
					bad = true
				}
			}
			if bad {
				continue
			}
			k := key(h)
			if _, ok := all[k]; !ok {
				all[k] = h
				st = append(st, h)
			}
		}
	}
	done := map[string]bool{}
	var R [][]int
	for _, g := range st {
		if done[key(g)] {
			continue
		}
		R = append(R, g)
		for x := 0; x < na; x++ {
			var h []int
			for _, a := range g {
				h = append(h, p.autMul[p.autMul[x][a]][p.inv[x]])
			}
			done[key(h)] = true
		}
	}
	sort.SliceStable(R, func(i, j int) bool { return len(R[i]) > len(R[j]) })
	return R
}

// ---------------------------------------------------------------- quotient and gluings

type Move struct {
	a, b  int   // face orbits (a<=b)
	x, y  []int // s3 pairs, all chambers of a (and of b)
	typ   int
	stabl int
}

type Q struct {
	c                  []int // flag -> chamber
	dv                 dev
	lv, lm, mk, ec, mv []int
	cs, cq             []int
	lms, st2, cst      int
	accept             func(v []int) bool
	srefl              bool // S contains a reflection
	p                  *Poly
	n                  int
	s                  [4][]int
	face               []int
	nf                 int
	auts               [][]int
	moves              []Move
	opt                [][]int // per face orbit
	types              [][]int // move ids per type
	off                float64
	corn               []int // tile vertex orbit of a chamber
	// search state
	m     []int // lower bound of the edge number
	tot   float64
	ch    chains
	pr    propState
	trT   []float64
	stamp []int
	st    int
	buf   []int
	nodes int64
	leafs int64
	fs    []int
}

func (p *Poly) quotient(S []int) *Q {
	c := make([]int, p.nfl)
	for i := range c {
		c[i] = -1
	}
	n := 0
	var rep []int
	for x := 0; x < p.nfl; x++ {
		if c[x] < 0 {
			for _, g := range S {
				c[p.auts[g][x]] = n
			}
			rep = append(rep, x)
			n++
		}
	}
	q := &Q{p: p, n: n, c: c}
	for i := 0; i < 3; i++ {
		q.s[i] = make([]int, n)
		for x := 0; x < n; x++ {
			q.s[i][x] = c[p.s[i][rep[x]]]
		}
	}
	q.s[3] = make([]int, n)
	for i := range q.s[3] {
		q.s[3][i] = -1
	}
	orb := func(a, b int) ([]int, int) {
		o := make([]int, n)
		for i := range o {
			o[i] = -1
		}
		k := 0
		for x := 0; x < n; x++ {
			if o[x] >= 0 {
				continue
			}
			st := []int{x}
			o[x] = k
			for i := 0; i < len(st); i++ {
				for _, j := range []int{a, b} {
					z := q.s[j][st[i]]
					if o[z] < 0 {
						o[z] = k
						st = append(st, z)
					}
				}
			}
			k++
		}
		return o, k
	}
	q.face, q.nf = orb(0, 1)
	q.fs = make([]int, q.nf)
	for _, a := range q.face {
		q.fs[a]++
	}
	q.corn, _ = orb(1, 2)
	q.auts = automorphisms(q.s[:3], n)
	// moves
	ids := map[string]int{}
	q.opt = make([][]int, q.nf)
	for a := 0; a < q.nf; a++ {
		x0 := 0
		for q.face[x0] != a {
			x0++
		}
		for y0 := 0; y0 < n; y0++ {
			if q.face[y0] < a {
				continue
			}
			m := map[int]int{x0: y0}
			st := []int{x0}
			ok := true
			for i := 0; i < len(st) && ok; i++ {
				for k := 0; k < 2; k++ {
					u, w := q.s[k][st[i]], q.s[k][m[st[i]]]
					if z, h := m[u]; !h {
						m[u] = w
						st = append(st, u)
					} else if z != w {
						ok = false
					}
				}
			}
			if !ok {
				continue
			}
			full := map[int]int{}
			for u, w := range m {
				if z, h := full[u]; h && z != w {
					ok = false
				}
				full[u] = w
				if z, h := full[w]; h && z != u {
					ok = false
				}
				full[w] = u
			}
			// size: b must be covered bijectively
			cnt := 0
			for z := 0; z < n; z++ {
				if q.face[z] == a || q.face[z] == q.face[y0] {
					cnt++
				}
			}
			if !ok || len(full) != cnt {
				continue
			}
			mv := Move{a: a, b: q.face[y0]}
			for z := 0; z < n; z++ {
				if w, h := full[z]; h {
					mv.x = append(mv.x, z)
					mv.y = append(mv.y, w)
				}
			}
			ids[fmt.Sprint(mv.x, mv.y)] = len(q.moves)
			q.moves = append(q.moves, mv)
		}
	}
	for i := range q.moves {
		q.moves[i].typ = -1
	}
	for i := range q.moves {
		if q.moves[i].typ >= 0 {
			continue
		}
		t := len(q.types)
		q.types = append(q.types, nil)
		for _, g := range q.auts {
			im := map[int]int{}
			for j, x := range q.moves[i].x {
				im[g[x]] = g[q.moves[i].y[j]]
			}
			mv := Move{}
			for z := 0; z < n; z++ {
				if w, h := im[z]; h {
					mv.x = append(mv.x, z)
					mv.y = append(mv.y, w)
				}
			}
			k := ids[fmt.Sprint(mv.x, mv.y)]
			if q.moves[k].typ < 0 {
				q.moves[k].typ = t
				q.types[t] = append(q.types[t], k)
			}
		}
	}
	// large types (small stabilizer of the first gluing) first
	ord := make([]int, len(q.types))
	for i := range ord {
		ord[i] = i
	}
	sort.SliceStable(ord, func(i, j int) bool { return len(q.types[ord[i]]) > len(q.types[ord[j]]) })
	nt := make([][]int, len(ord))
	for i, t := range ord {
		nt[i] = q.types[t]
		for _, k := range nt[i] {
			q.moves[k].typ = i
		}
	}
	q.types = nt
	for i, mv := range q.moves {
		q.opt[mv.a] = append(q.opt[mv.a], i)
		if mv.b != mv.a {
			q.opt[mv.b] = append(q.opt[mv.b], i)
		}
	}
	q.off = 0.5 - 1/float64(p.deg)
	q.m = make([]int, n)
	q.stamp = make([]int, n)
	for i := 0; i < 3; i++ {
		for x := 0; x < n; x++ {
			q.srefl = q.srefl || q.s[i][x] == x
		}
	}
	q.initChains()
	if len(S) == 1 && typeOrder != 0 {
		q.reorder()
	}
	return q
}

func least(r int) int {
	for _, v := range []int{1, 2, 3, 4, 6} {
		if v*r >= 3 {
			return v * r
		}
	}
	return 99
}

const kmin = 4.0/48 - 1e-6

// open chains of wedges around edges: for an open slot x (s3 unset) oth[x] is the open slot at the other
// end of its chain (-1: the chain ends there in a mirror), cnt[x] the number of chambers of the chain
// strict mode (vertex links simplicial, as in every tiling by convex tiles): lower bounds lo[x] of the edge number of the
// chain of x, nx[x] the next possible value, best[k] = largest curvature still possible at corner k, totC their sum
type propState struct {
	lo, nx []int
	best   []float64
	tot    float64
	trX    [][3]int
	trK    []int
	trB    []float64
	marks  [][3]int
	trT    []float64
	ce     [][3]int // one chamber on each of the three edges of a corner orbit, per flag type
	w      []float64
}

var strict bool

func nextDeg(r int) int {
	a := 0
	for _, v := range []int{1, 2, 3, 4, 6} {
		if v*r >= 3 {
			a++
			if a == 2 {
				return v * r
			}
		}
	}
	return 99
}

func (q *Q) initStrict() {
	p := &q.pr
	p.lo = make([]int, q.n)
	p.nx = make([]int, q.n)
	for x := range p.lo {
		p.lo[x], p.nx[x] = 3, 4
	}
	nc := len(q.ch.cf)
	for k := 0; k < nc; k++ {
		x := q.ch.cf[k][0]
		// edges of the corner: x, s1 x, s1 s2 x (vertex degree 3)
		p.ce = append(p.ce, [3]int{x, q.s[1][x], q.s[1][q.s[2][x]]})
		p.w = append(p.w, float64(len(q.ch.cf[k])))
		p.best = append(p.best, 0)
		p.best[k] = p.w[k] * bestCorner([3]int{3, 3, 3}, [3]int{4, 4, 4})
		p.tot += p.best[k]
	}
}

// largest value of (1/a+1/b+1/c)/3 - 1/6 per chamber; two edges of degree 3 at a corner force a tetrahedral link, that is
// all three of degree 3
func bestCorner(lo, nx [3]int) float64 {
	n3 := 0
	for _, a := range lo {
		if a == 3 {
			n3++
		}
	}
	if n3 == 2 {
		b := -1
		for i := range lo {
			if lo[i] == 3 && (b < 0 || nx[i] < nx[b]) {
				b = i
			}
		}
		lo[b] = nx[b]
	}
	return (1/float64(lo[0])+1/float64(lo[1])+1/float64(lo[2]))/3 - 1.0/6
}

// after an admissible gluing: walk the chains through the new face, update the corner bounds
func (q *Q) strictUpdate(id int) bool {
	p := &q.pr
	p.marks = append(p.marks, [3]int{len(p.trX), len(p.trK), 0})
	p.trT = append(p.trT, p.tot)
	s2, s3 := q.s[2], q.s[3]
	q.st++
	st := q.st
	var cs [256]int
	nk := 0
	for _, x := range q.moves[id].x {
		if q.stamp[x] == st {
			continue
		}
		B := append(q.buf[:0], x)
		closed := false
		mir := 0
		c, two := x, true
		for dir := 0; dir < 2; dir++ {
			c, two = x, dir == 0
			for {
				var d int
				if two {
					d = s2[c]
				} else if d = s3[c]; d < 0 {
					break
				}
				if d == c {
					mir++
					break
				}
				c, two = d, !two
				if c == x {
					closed = true
					break
				}
				B = append(B, c)
			}
			if closed {
				break
			}
		}
		n := len(B)
		var lo, nx int
		if closed {
			lo, nx = least(n/2), nextDeg(n/2)
		} else if mir == 2 {
			lo, nx = least(n), nextDeg(n)
		} else {
			w := n / 2
			if mir == 1 {
				w = n
			}
			if w < 3 {
				w = 3
			}
			lo, nx = w, w+1
		}
		for _, y := range B {
			q.stamp[y] = st
			if p.lo[y] != lo || p.nx[y] != nx {
				p.trX = append(p.trX, [3]int{y, p.lo[y], p.nx[y]})
				p.lo[y], p.nx[y] = lo, nx
				k := q.corn[y]
				have := false
				for i := 0; i < nk; i++ {
					have = have || cs[i] == k
				}
				if !have {
					cs[nk] = k
					nk++
				}
			}
		}
		q.buf = B[:0]
	}
	for i := 0; i < nk; i++ {
		k := cs[i]
		e := p.ce[k]
		b := p.w[k] * bestCorner([3]int{p.lo[e[0]], p.lo[e[1]], p.lo[e[2]]}, [3]int{p.nx[e[0]], p.nx[e[1]], p.nx[e[2]]})
		if b != p.best[k] {
			p.trK = append(p.trK, k)
			p.trB = append(p.trB, p.best[k])
			p.tot += b - p.best[k]
			p.best[k] = b
		}
	}
	return p.tot >= kmin
}

func (q *Q) strictUndo() {
	p := &q.pr
	mk := p.marks[len(p.marks)-1]
	p.marks = p.marks[:len(p.marks)-1]
	for i := len(p.trX) - 1; i >= mk[0]; i-- {
		t := p.trX[i]
		p.lo[t[0]], p.nx[t[0]] = t[1], t[2]
	}
	p.trX = p.trX[:mk[0]]
	for i := len(p.trK) - 1; i >= mk[1]; i-- {
		p.best[p.trK[i]] = p.trB[i]
	}
	p.trK, p.trB = p.trK[:mk[1]], p.trB[:mk[1]]
	p.tot = p.trT[len(p.trT)-1]
	p.trT = p.trT[:len(p.trT)-1]
}

type chains struct {
	oth, cnt []int
	open     []int     // open slots per tile corner
	px, py   [][]int   // per move: each s3 pair once
	corners  [][]int   // per move: corners touched
	cf       [][]int   // chambers of a corner
	wo, wc   []float64 // chain bound tables: open cyclic by chambers, and closed by r
	lev      []int
	prop     []bool // strict update done at this level
}

func (q *Q) initChains() {
	c := &q.ch
	c.oth = make([]int, q.n)
	c.cnt = make([]int, q.n)
	for x := 0; x < q.n; x++ {
		if q.s[2][x] == x {
			c.oth[x], c.cnt[x] = -1, 1
		} else {
			c.oth[x], c.cnt[x] = q.s[2][x], 2
		}
	}
	nc := 0
	for _, a := range q.corn {
		if a >= nc {
			nc = a + 1
		}
	}
	c.open = make([]int, nc)
	c.cf = make([][]int, nc)
	for x, a := range q.corn {
		c.open[a]++
		c.cf[a] = append(c.cf[a], x)
	}
	for _, mv := range q.moves {
		var px, py, cs []int
		for i, x := range mv.x {
			if x <= mv.y[i] {
				px = append(px, x)
				py = append(py, mv.y[i])
			}
			have := false
			for _, a := range cs {
				have = have || a == q.corn[x]
			}
			if !have {
				cs = append(cs, q.corn[x])
			}
		}
		c.px = append(c.px, px)
		c.py = append(c.py, py)
		c.corners = append(c.corners, cs)
	}
	c.wo = make([]float64, 2*q.n+2)
	c.wc = make([]float64, 2*q.n+2)
	for i := 1; i < len(c.wo); i++ {
		c.wo[i] = 1 / math.Max(3, float64(i))
		c.wc[i] = 1 / float64(least(i))
	}
	q.tot = 0
	for x := 0; x < q.n; x++ {
		q.tot += 1.0/3 - q.off
	}
	if strict {
		q.initStrict()
	}
}

// contribution of a chain with n chambers; mir: one end is a mirror
func (c *chains) wOpen(n int, mir bool) float64 {
	if mir {
		return float64(n) * c.wo[n]
	}
	return float64(n) * c.wo[n/2]
}

// apply move id; false if some closed vertex or the total curvature is not positive enough.
// Always to be followed by undo.
func (q *Q) apply(id int) bool {
	c := &q.ch
	px, py := c.px[id], c.py[id]
	q.trT = append(q.trT, q.tot)
	done := 0
	good := true
	oth, cnt := c.oth, c.cnt
	var clos [128]int
	nclos := 0
	for i, x := range px {
		y := py[i]
		a := oth[x]
		done++
		if x == y {
			n := cnt[x]
			if a == -1 {
				q.tot += float64(n)*c.wc[n] - c.wOpen(n, true)
				clos[nclos] = x
				nclos++
			} else {
				q.tot += c.wOpen(n, true) - c.wOpen(n, false)
				oth[a] = -1
			}
		} else if a == y {
			n := cnt[x]
			q.tot += float64(n)*c.wc[n/2] - c.wOpen(n, false)
			clos[nclos] = x
			nclos++
		} else {
			b := oth[y]
			nx, ny := cnt[x], cnt[y]
			n := nx + ny
			q.tot -= c.wOpen(nx, a == -1) + c.wOpen(ny, b == -1)
			if a >= 0 {
				oth[a] = b
				cnt[a] = n
			}
			if b >= 0 {
				oth[b] = a
				cnt[b] = n
			}
			if a == -1 && b == -1 {
				q.tot += float64(n) * c.wc[n]
				clos[nclos] = x
				nclos++
			} else {
				q.tot += c.wOpen(n, a == -1 || b == -1)
			}
		}
		if q.tot < kmin {
			good = false
			break
		}
	}
	c.lev = append(c.lev, done)
	if !good {
		return false // undo() sees that s3 is not set
	}
	s1, s2, s3 := q.s[1], q.s[2], q.s[3]
	for i, x := range px {
		y := py[i]
		s3[x], s3[y] = y, x
		c.open[q.corn[x]]--
		if x != y {
			c.open[q.corn[y]]--
		}
	}
	for _, x := range clos[:nclos] {
		r, z := 0, x
		for {
			z = s3[s2[z]]
			r++
			if z == x {
				break
			}
		}
		m := least(r)
		z = x
		for {
			q.m[z] = m
			w := s2[z]
			q.m[w] = m
			z = s3[w]
			if z == x {
				break
			}
		}
	}
	c.prop = append(c.prop, false)
	if strict {
		c.prop[len(c.prop)-1] = true
		if !q.strictUpdate(id) {
			return false
		}
	}
	if noPrune {
		return true
	}
	for _, k := range c.corners[id] {
		if c.open[k] > 0 {
			continue
		}
		x := c.cf[k][0]
		// a new stamp for every corner: a component left early must not hide its open corners from the next corner
		q.st++
		st := q.st
		if strict && q.p.name == "dodeca" && !q.srefl && px[0] == py[0] {
			e := q.pr.ce[k]
			if s3[e[0]] == e[0] && s3[e[2]] == e[2] && s3[s2[e[1]]] == s2[e[1]] {
				return false
			}
		}
		B := append(q.buf[:0], x)
		q.stamp[x] = st
		v := 0.0
		closed := true
		for i := 0; i < len(B); i++ {
			y := B[i]
			if c.open[q.corn[y]] > 0 {
				closed = false
				break
			}
			if strict {
				k := q.corn[y]
				v += q.pr.best[k] / q.pr.w[k]
			} else {
				v += 1/float64(q.m[y]) - q.off
			}
			if z := s1[y]; q.stamp[z] != st {
				q.stamp[z] = st
				B = append(B, z)
			}
			if z := s2[y]; q.stamp[z] != st {
				q.stamp[z] = st
				B = append(B, z)
			}
			if z := s3[y]; q.stamp[z] != st {
				q.stamp[z] = st
				B = append(B, z)
			}
		}
		q.buf = B[:0]
		if !closed { // stamps of this component must not hide another corner: they belong to the same open vertex
			continue
		}
		if v < kmin {
			return false
		}
		if strict && !noLink && !q.vertexFeasible(B) {
			return false
		}
	}
	return true
}

func (q *Q) undo(id int) {
	c := &q.ch
	px, py := c.px[id], c.py[id]
	done := c.lev[len(c.lev)-1]
	c.lev = c.lev[:len(c.lev)-1]
	s3 := q.s[3]
	if done == len(px) && s3[px[0]] >= 0 {
		if c.prop[len(c.prop)-1] {
			q.strictUndo()
		}
		c.prop = c.prop[:len(c.prop)-1]
		for i, x := range px {
			y := py[i]
			s3[x], s3[y] = -1, -1
			c.open[q.corn[x]]++
			if x != y {
				c.open[q.corn[y]]++
			}
		}
	}
	oth, cnt := c.oth, c.cnt
	for i := done - 1; i >= 0; i-- {
		x, y := px[i], py[i]
		a := oth[x]
		if x == y {
			if a >= 0 {
				oth[a] = x
			}
		} else if a != y {
			b := oth[y]
			if a >= 0 {
				oth[a] = x
				cnt[a] = cnt[x]
			}
			if b >= 0 {
				oth[b] = y
				cnt[b] = cnt[y]
			}
		}
	}
	q.tot = q.trT[len(q.trT)-1]
	q.trT = q.trT[:len(q.trT)-1]
}

// next: the face orbit to be glued next, by the weights
// order of the move types: large types first, among equals the ones whose first gluing builds the longest chains
var typeOrder = 1

// the weights of the option -rule in use
var variant int

func (q *Q) reorder() {
	sc := make([]float64, len(q.types))
	for t, L := range q.types {
		mv := &q.moves[L[0]]
		q.apply(L[0])
		for f := 0; f < q.nf; f++ {
			if f == mv.a || f == mv.b {
				continue
			}
			s := 0.0
			for x := 0; x < q.n; x++ {
				if q.face[x] == f {
					s += float64(q.ch.cnt[x] * q.ch.cnt[x])
				}
			}
			sc[t] = math.Max(sc[t], s)
		}
		q.undo(L[0])
	}
	ord := make([]int, len(q.types))
	for i := range ord {
		ord[i] = i
	}
	sort.SliceStable(ord, func(i, j int) bool {
		a, b := ord[i], ord[j]
		if typeOrder == 1 && len(q.types[a]) != len(q.types[b]) {
			return len(q.types[a]) > len(q.types[b])
		}
		return sc[a] > sc[b]
	})
	nt := make([][]int, len(ord))
	for i, t := range ord {
		nt[i] = q.types[t]
		for _, k := range nt[i] {
			q.moves[k].typ = i
		}
	}
	q.types = nt
}

func (q *Q) next(typ int) int {
	var sc [64]int
	for x := 0; x < q.n; x++ {
		if q.s[3][x] < 0 {
			w := q.ch.cnt[x]
			if q.ch.oth[x] >= 0 {
				w /= 2
			}
			sc[q.face[x]] += weight[variant][min(w, 15)]
		}
	}
	b, bf := -1.0, -1
	for f := 0; f < q.nf; f++ {
		if sc[f] > 0 {
			c := float64(sc[f]) / float64(q.fs[f])
			if c > b {
				b, bf = c, f
			}
		}
	}
	return bf
}

// weight of an open slot by the length of its chain
var weight = [][16]int{
	{10, 10, 10, 10, 17, 26, 37, 50, 65, 82, 101, 122, 145, 170, 197, 226},
	{1, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225},
	{1, 1, 3, 30, 40, 50, 60, 70, 80, 90, 100, 100, 100, 100, 100, 100},
	{1, 1, 3, 30, 100, 150, 200, 250, 300, 300, 300, 300, 300, 300, 300, 300},
	{1, 1, 10, 100, 300, 500, 700, 900, 1100, 1300, 1500, 1500, 1500, 1500, 1500, 1500},
	{1, 1, 5, 25, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52},
}

func (q *Q) search(typ int, leaf func()) {
	f := q.next(typ)
	if f < 0 {
		q.leafs++
		leaf()
		return
	}
	for _, id := range q.opt[f] {
		mv := &q.moves[id]
		if mv.typ < typ || q.s[3][mv.x[0]] >= 0 || q.s[3][mv.y[0]] >= 0 {
			continue
		}
		if q.apply(id) {
			q.nodes++
			q.search(typ, leaf)
		}
		q.undo(id)
	}
}

// ---------------------------------------------------------------- leaf: branchings

type Leaf struct {
	eo, rs   []int // edge orbit of a chamber, r of the orbit
	path     []bool
	vo       []int
	nv       int
	m        []int
	v        []int
	es       []int // edge orbit sizes
	branches [][]int
	over     bool // more than maxBranch branchings: the list is not complete
	cnt      [][]int
	links    []*linkInfo
}

var maxBranch = 4000

// are the edge numbers v[e]*rs[e] admissible? v[e]=0: not yet known, the least value is used and only the curvature bound tested
func (q *Q) check(L *Leaf, v []int) bool {
	f, s := false, false
	for _, x := range v {
		f = f || x == 4
		s = s || x == 6
	}
	if f && s {
		return false
	}
	for w := range L.cnt {
		k := 0.0
		all := true
		for e, c := range L.cnt[w] {
			if c == 0 {
				continue
			}
			if v[e] == 0 {
				all = false
				k += float64(c) * (1/float64(least(L.rs[e])) - q.off)
			} else {
				k += float64(c) * (1/float64(v[e]*L.rs[e]) - q.off)
			}
		}
		if k < kmin {
			return false
		}
		if all {
			n := 4 / k
			if math.Abs(n-math.Round(n)) > 1e-6 || !ords[int(math.Round(n))] || L.links[w].bad(v) {
				return false
			}
		}
	}
	return true
}

var ords = [49]bool{1: true, 2: true, 3: true, 4: true, 6: true, 8: true, 12: true, 16: true, 24: true, 48: true}

// noPrune: control mode, closed vertices are not tested during the search but only at the complete gluing
var noPrune = opt("noprune") != ""
var bstat [4]int64 // killed by the boundary count alone, killed with all branchings, kept, branchings kept
var listOnly = opt("list") != ""
var listCnt [64]int64
var noLink = opt("nolinks") != ""

func (q *Q) leafNoBranch() *Leaf {
	b := maxBranch
	maxBranch = -1
	L := q.leaf()
	maxBranch = b
	return L
}

func (q *Q) leaf() *Leaf {
	L := &Leaf{eo: make([]int, q.n), vo: make([]int, q.n)}
	for x := range L.eo {
		L.eo[x], L.vo[x] = -1, -1
	}
	s1, s2, s3 := q.s[1], q.s[2], q.s[3]
	for x := 0; x < q.n; x++ {
		if L.eo[x] >= 0 {
			continue
		}
		// period of s3 s2
		c, r := x, 0
		for {
			c = s3[s2[c]]
			r++
			if c == x {
				break
			}
		}
		k := len(L.rs)
		L.rs = append(L.rs, r)
		st := []int{x}
		L.eo[x] = k
		pth := false
		for i := 0; i < len(st); i++ {
			y := st[i]
			for _, z := range []int{q.s[0][y], s2[y], s3[y]} {
				if L.eo[z] < 0 {
					L.eo[z] = k
					st = append(st, z)
				}
			}
			if s2[y] == y || s3[y] == y {
				pth = true
			}
		}
		L.path = append(L.path, pth)
		L.es = append(L.es, len(st))
	}
	for x := 0; x < q.n; x++ {
		if L.vo[x] >= 0 {
			continue
		}
		st := []int{x}
		L.vo[x] = L.nv
		for i := 0; i < len(st); i++ {
			y := st[i]
			for _, z := range []int{s1[y], s2[y], s3[y]} {
				if L.vo[z] < 0 {
					L.vo[z] = L.nv
					st = append(st, z)
				}
			}
		}
		L.nv++
	}
	ne := len(L.rs)
	cnt := make([][]int, L.nv)
	last := make([]int, L.nv)
	for i := range cnt {
		cnt[i] = make([]int, ne)
	}
	for x := 0; x < q.n; x++ {
		cnt[L.vo[x]][L.eo[x]]++
		if L.eo[x] > last[L.vo[x]] {
			last[L.vo[x]] = L.eo[x]
		}
	}
	L.v = make([]int, ne)
	links := make([]*linkInfo, L.nv)
	for w := range links {
		links[w] = q.link(L, w)
	}
	L.cnt, L.links = cnt, links
	if maxBranch < 0 {
		return L
	}
	// curvature of every vertex orbit with the chosen, and for the rest the least, edge numbers
	cur := make([]float64, L.nv)
	for w := range cur {
		for e := 0; e < ne; e++ {
			cur[w] += float64(cnt[w][e]) * (1/float64(least(L.rs[e])) - q.off)
		}
	}
	var rec func(i int)
	rec = func(i int) {
		if L.over {
			return
		}
		if i == ne {
			if q.accept != nil && !q.accept(L.v) {
				return
			}
			if len(L.branches) >= maxBranch {
				L.over = true
				return
			}
			L.branches = append(L.branches, append([]int{}, L.v...))
			return
		}
		for _, v := range []int{1, 2, 3, 4, 6} {
			if v*L.rs[i] < 3 {
				continue
			}
			L.v[i] = v
			good := true
			if v == 4 || v == 6 { // no crystallographic point group contains rotations of both orders
				for e := 0; e < i; e++ {
					if L.v[e] == 10-v {
						good = false
					}
				}
			}
			var save []float64
			save = append(save, cur...)
			for w := 0; w < L.nv; w++ {
				if cnt[w][i] > 0 {
					cur[w] += float64(cnt[w][i]) * (1/float64(v*L.rs[i]) - 1/float64(least(L.rs[i])))
					if cur[w] < kmin {
						good = false
					}
				}
			}
			for w := 0; w < L.nv && good; w++ {
				if last[w] != i {
					continue
				}
				k := cur[w]
				if k < kmin {
					good = false
					break
				}
				n := 4 / k
				if math.Abs(n-math.Round(n)) > 1e-6 || !ords[int(math.Round(n))] || links[w].bad(L.v) {
					good = false
				}
			}
			if good {
				rec(i + 1)
			}
			copy(cur, save)
		}
	}
	rec(0)
	return L
}

// combinatorial data of the link of a vertex orbit, independent of the branching
type linkInfo struct {
	bdry, orient bool
	cone, corner []int    // orders from the pairs (1,2) and (1,3)
	ce           [][3]int // (2,3)-orbits: edge orbit, r, 1 if a path
}

func (q *Q) link(L *Leaf, w int) *linkInfo {
	I := &linkInfo{orient: true}
	par := make([]int, q.n)
	x0 := -1
	for x := range par {
		par[x] = -1
		if L.vo[x] == w && x0 < 0 {
			x0 = x
		}
	}
	par[x0] = 0
	st := []int{x0}
	for i := 0; i < len(st); i++ {
		for k := 1; k < 4; k++ {
			z := q.s[k][st[i]]
			if z == st[i] {
				I.bdry = true
			} else if par[z] >= 0 {
				if par[z] == par[st[i]] {
					I.orient = false
				}
			} else {
				par[z] = 1 - par[st[i]]
				st = append(st, z)
			}
		}
	}
	for _, ij := range [][2]int{{1, 2}, {1, 3}, {2, 3}} {
		seen := make([]bool, q.n)
		for _, x := range st {
			if seen[x] {
				continue
			}
			c, r := x, 0
			for {
				c = q.s[ij[1]][q.s[ij[0]][c]]
				r++
				if c == x {
					break
				}
			}
			o := []int{x}
			seen[x] = true
			pth := 0
			for i := 0; i < len(o); i++ {
				for _, k := range ij {
					z := q.s[k][o[i]]
					if z == o[i] {
						pth = 1
					}
					if !seen[z] {
						seen[z] = true
						o = append(o, z)
					}
				}
			}
			m := 2
			if ij == [2]int{1, 2} {
				m = q.p.deg
			}
			if ij == [2]int{2, 3} {
				I.ce = append(I.ce, [3]int{L.eo[x], r, pth})
			} else if v := m / r; v > 1 {
				if pth == 1 {
					I.corner = append(I.corner, v)
				} else {
					I.cone = append(I.cone, v)
				}
			}
		}
	}
	return I
}

// is the spherical 2-orbifold bad (a sphere or disc with one, or two unequal, cone or corner points)?
func (I *linkInfo) bad(v []int) bool {
	cone, corner := I.cone, I.corner
	for _, e := range I.ce {
		if v[e[0]] > 1 {
			if e[2] == 1 {
				corner = append(corner[:len(corner):len(corner)], v[e[0]])
			} else {
				cone = append(cone[:len(cone):len(cone)], v[e[0]])
			}
		}
	}
	two := func(a []int) bool { return len(a) == 1 || len(a) == 2 && a[0] != a[1] }
	if !I.bdry {
		if !I.orient {
			return false // projective plane with at most one cone point: good
		}
		return two(cone)
	}
	// with a boundary and positive curvature: a disc
	return len(cone) == 0 && two(corner)
}

// canonical form of (s3, m)
func (q *Q) canon(m []int) string {
	var best []byte
	cur := make([]byte, 2*q.n)
	inv := make([]int, q.n)
	for _, g := range q.auts {
		for x, y := range g {
			inv[y] = x
		}
		less := best == nil
		ok := true
		for y := 0; y < q.n && ok; y++ {
			x := inv[y]
			a := byte(g[q.s[3][x]])
			cur[y] = a
			if !less {
				if a < best[y] {
					less = true
				} else if a > best[y] {
					ok = false
				}
			}
		}
		for y := 0; y < q.n && ok; y++ {
			a := byte(m[inv[y]])
			cur[q.n+y] = a
			if !less {
				if a < best[q.n+y] {
					less = true
				} else if a > best[q.n+y] {
					ok = false
				}
			}
		}
		if ok && less {
			best = append(best[:0], cur...)
		}
	}
	return string(best)
}

// ---------------------------------------------------------------- main

func main() {
	runtime.GOMAXPROCS(1)
	lowPriority()
	if opt("progress") != "" {
		go progress()
	}
	if len(args) < 4 || args[1] == "test" && len(args) < 7 {
		fmt.Println("usage: see the head of main.go")
		return
	}
	solid := args[1]
	if solid == "test" {
		testListMain()
		return
	}
	if solid == "presentation" {
		presMain(args[2], args[3])
		return
	}
	p := build(solid)
	if opt("strict") != "" {
		if p.deg != 3 {
			panic("-strict is written for tiles with three edges at every vertex")
		}
		strict = true
		fmt.Println("strict tilings: only vertex links without loops and multiple edges")
	}
	for _, g := range pgs {
		g.dod = p.name == "dodeca"
	}
	Ss := p.subgroups()
	lim, _ := strconv.Atoi(args[3])
	state := ""
	if len(args) > 4 {
		state = args[4]
	}
	if r := opt("rule"); r != "" {
		variant, _ = strconv.Atoi(r)
	}
	lo, hi := 0, len(Ss)-1
	if args[2] != "all" {
		a, b, two := strings.Cut(args[2], "-")
		lo, _ = strconv.Atoi(a)
		hi = lo
		if two {
			hi, _ = strconv.Atoi(b)
		}
	}
	t0 := time.Now()
	fmt.Printf("%s: %d flags, %d-gons, vertex degree %d, %d stabilizer classes\n", solid, p.nfl, p.q, p.deg, len(Ss))
	var T [6]int64
	for k, S := range Ss {
		if k < lo || k > hi {
			continue
		}
		ro := 0
		for _, g := range S {
			if p.autRot[g] {
				ro++
			}
		}
		q := p.quotient(S)
		curQ = q
		fin := q.run(k, S, ro, t0, time.Duration(lim)*time.Second, state, &T)
		if !fin {
			fmt.Printf("STOPPED at the time limit in S%d, %v\n", k, time.Since(t0))
			return
		}
	}
	fmt.Printf("TOTAL gluings %d symbols %d with-hom %d euclidean %d undecided %d\n", T[0], T[1], T[2], T[3], T[4])
	fmt.Printf("complete, %v\n", time.Since(t0))
}

type task struct {
	typ int
	mv  int
	sec int // second move id, -1 when the first completes the gluing
}

func (q *Q) run(k int, S []int, ro int, t0 time.Time, lim time.Duration, state string, T *[6]int64) bool {
	// root tasks
	var tasks []task
	for t, L := range q.types {
		if q.apply(L[0]) {
			f := q.next(t)
			if f < 0 {
				tasks = append(tasks, task{t, L[0], -1})
			} else {
				for _, id := range q.opt[f] {
					m2 := &q.moves[id]
					if m2.typ >= t && q.s[3][m2.x[0]] < 0 && q.s[3][m2.y[0]] < 0 {
						tasks = append(tasks, task{t, L[0], id})
					}
				}
			}
		}
		q.undo(L[0])
	}
	start := 0
	var out, tl *os.File
	seenG := map[string]bool{}
	var c [6]int64
	if state != "" {
		fn := fmt.Sprintf("%s-S%d", state, k)
		if b, err := os.ReadFile(fn + ".tasks"); err == nil {
			for _, l := range strings.Split(strings.TrimSpace(string(b)), "\n") {
				w := strings.Fields(l)
				if len(w) > 8 && w[0] == "task" {
					start++
					for i := 0; i < 5; i++ {
						v, _ := strconv.ParseInt(w[4+i], 10, 64)
						c[i] += v
					}
				}
			}
		}
		out, _ = os.OpenFile(fn+".sym", os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0644)
		tl, _ = os.OpenFile(fn+".tasks", os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0644)
		defer out.Close()
		defer tl.Close()
	}
	var w *bufio.Writer
	if out != nil {
		w = bufio.NewWriter(out)
	}
	for i := start; i < len(tasks); i++ {
		if time.Since(t0) > lim {
			return false
		}
		var d [6]int64
		tk := tasks[i]
		n0 := q.nodes
		leaf := func() {
			d[5]++
			q.process(k, seenG, &d, w)
		}
		q.apply(tk.mv)
		if tk.sec < 0 {
			leaf()
		} else {
			if q.apply(tk.sec) {
				q.search(tk.typ, leaf)
			}
			q.undo(tk.sec)
		}
		q.undo(tk.mv)
		if w != nil {
			w.Flush()
			fmt.Fprintf(tl, "task %d of %d %d %d %d %d %d leaves %d nodes %d t %.1f\n", i, len(tasks), d[0], d[1], d[2], d[3], d[4], d[5], q.nodes-n0, time.Since(t0).Seconds())
		}
		for j := range c {
			c[j] += d[j]
		}
	}
	fmt.Printf("S%-2d order %2d (rotations %2d) chambers %3d face orbits %2d autos %3d move types %2d | gluings %d symbols %d with-hom %d euclidean %d undecided %d | t %.1fs\n",
		k, len(S), ro, q.n, q.nf, len(q.auts), len(q.types), c[0], c[1], c[2], c[3], c[4], time.Since(t0).Seconds())
	for j := range c {
		T[j] += c[j]
	}
	return true
}

// a complete gluing: new ones are counted, branched and tested
func (q *Q) process(k int, seen map[string]bool, d *[6]int64, w *bufio.Writer) {
	if q.p.nf > 8 {
		// all faces on mirrors: excluded for the dodecahedron and the icosahedron by Lemma 8.4 of the paper
		all := true
		for x, y := range q.s[3] {
			all = all && x == y
		}
		if all {
			stat[7]++
			return
		}
	}
	zero := make([]int, q.n)
	key := q.canon(zero)[:q.n]
	h := hash128(key)
	if seen[h] {
		return
	}
	seen[h] = true
	if strict && q.p.name == "dodeca" && q.n == 120 {
		L := q.leafNoBranch()
		if B := q.boundary(L); B != nil {
			if !B.possible(L) {
				bstat[0]++
				return
			}
			m := maxBranch
			maxBranch = 100000
			L = q.leaf()
			maxBranch = m
			if !L.over {
				B.filter(L)
			}
			if len(L.branches) == 0 && !L.over {
				bstat[1]++
				return
			}
			bstat[2]++
			bstat[3] += int64(len(L.branches))
		}
	}
	if listOnly { // write the gluing (s3 of the least chamber of every face orbit) for the separate test run
		b := make([]byte, q.nf)
		mir := 0
		for x := q.n - 1; x >= 0; x-- {
			b[q.face[x]] = byte(q.s[3][x])
			if q.s[3][x] == x {
				mir++
			}
		}
		w.Write(b)
		d[0]++
		listCnt[mir*q.nf/q.n]++
		return
	}
	// all admissible edge numbers; if there are more than maxBranch of them they are left to the search (nil = unknown)
	mb := maxBranch
	if strict && !noLink {
		maxBranch = 1000000 // the link filter below is cheap (it works vertex by vertex)
	}
	L := q.leaf()
	if L.over {
		q.accept = q.homologyFilter(L)
		maxBranch = 3000000
		L = q.leaf()
		q.accept = nil
		fmt.Fprintf(os.Stderr, "homology filter: %d branchings left, over %v\n", len(L.branches), L.over)
	}
	maxBranch = mb
	if len(L.branches) == 0 && !L.over {
		return
	}
	stat[5] += int64(len(L.branches))
	if strict && !L.over && !noLink {
		q.filterLinks(L)
		if len(L.branches) == 0 {
			return
		}
		if len(L.branches) > 4000 {
			L.over = true
		}
		stat2[5] += int64(len(L.branches))
		stat2[6]++
	}
	if len(L.branches) > 4000 {
		L.over = true
	}
	if L.over {
		stat[9]++
	}
	d[0]++
	best := map[string]int{}
	q.euclidAll(L, func(m []int, r Res) {
		c := q.canon(m)
		v, ok := best[c]
		if !ok {
			d[1]++
			d[2]++
		}
		if !ok || r.verdict == 1 && v != 1 || r.verdict == 2 && v == 0 {
			if v == 2 {
				d[4]--
			}
			if r.verdict == 1 {
				d[3]++
				if bctl && q.n == q.p.nfl {
					if B := q.boundary(L); B != nil {
						v := make([]int, len(L.rs))
						for x := range m {
							v[L.eo[x]] = m[x] / L.rs[L.eo[x]]
						}
						fmt.Println("control: mirror faces", B.k, "excess/12", B.excess(q.p.q, v), r.note)
					}
				}
			}
			if r.verdict == 2 {
				d[4]++
			}
			best[c] = r.verdict
			if r.verdict > 0 && w != nil {
				fmt.Fprintf(w, "S%d verdict %d %s s3 %v m %v phi %s\n", k, r.verdict, r.note, q.s[3], m, r.phi)
			}
		}
	})
}

func hash128(s string) string {
	a, b := uint64(14695981039346656037), uint64(0x9E3779B97F4A7C15)
	for i := 0; i < len(s); i++ {
		a = (a ^ uint64(s[i])) * 1099511628211
		b = (b + uint64(s[i]) + 1) * 0xD6E8FEB86659FD93
		b ^= b >> 32
	}
	r := make([]byte, 16)
	for i := 0; i < 8; i++ {
		r[i] = byte(a >> (8 * i))
		r[8+i] = byte(b >> (8 * i))
	}
	return string(r)
}
