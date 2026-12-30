package main

import (
	"fmt"
	"sort"
)

// The full symmetry group W of the polyhedron {p,q}, realised as permutations of 7 points
// (first five: the alternating or symmetric part, last two: the central involution).
// Flags of K = elements of W; s_i acts by right multiplication; Aut K acts on the left.

type Perm [7]uint8

func pmul(a, b Perm) (c Perm) { // first a then b
	for i := range c {
		c[i] = b[a[i]]
	}
	return
}

func pid() (c Perm) {
	for i := range c {
		c[i] = uint8(i)
	}
	return
}

func pord(a Perm) int {
	b := a
	k := 1
	for b != pid() {
		b = pmul(b, a)
		k++
	}
	return k
}

type Poly struct {
	name string
	p, q int
	n    int
	mul  [][]int16
	inv  []int16
	rs   [3][]int16
	sgn  []int8
	ord  []int
}

func closure(gens []Perm) []Perm {
	seen := map[Perm]bool{pid(): true}
	l := []Perm{pid()}
	for i := 0; i < len(l); i++ {
		for _, g := range gens {
			h := pmul(l[i], g)
			if !seen[h] {
				seen[h] = true
				l = append(l, h)
			}
		}
	}
	return l
}

func newPoly(name string) *Poly {
	var p, q, n int
	var gens []Perm
	c := Perm{0, 1, 2, 3, 4, 6, 5}
	switch name {
	case "tetra":
		p, q, n = 3, 3, 24
		gens = []Perm{{1, 0, 2, 3, 4, 5, 6}, {1, 2, 3, 0, 4, 5, 6}}
	case "octa":
		p, q, n = 3, 4, 48
		gens = []Perm{{1, 0, 2, 3, 4, 5, 6}, {1, 2, 3, 0, 4, 5, 6}, c}
	case "cube":
		p, q, n = 4, 3, 48
		gens = []Perm{{1, 0, 2, 3, 4, 5, 6}, {1, 2, 3, 0, 4, 5, 6}, c}
	case "icosa":
		p, q, n = 3, 5, 120
		gens = []Perm{{1, 2, 0, 3, 4, 5, 6}, {1, 2, 3, 4, 0, 5, 6}, c}
	case "dodeca":
		p, q, n = 5, 3, 120
		gens = []Perm{{1, 2, 0, 3, 4, 5, 6}, {1, 2, 3, 4, 0, 5, 6}, c}
	default:
		panic("name")
	}
	el := closure(gens)
	if len(el) != n {
		panic("group order")
	}
	var invs []Perm
	for _, g := range el {
		if pord(g) == 2 {
			invs = append(invs, g)
		}
	}
	for _, a := range invs {
		for _, b := range invs {
			if pord(pmul(a, b)) != p {
				continue
			}
			for _, d := range invs {
				if pord(pmul(b, d)) != q || pord(pmul(a, d)) != 2 {
					continue
				}
				s := [3]Perm{a, b, d}
				l := closure(s[:])
				if len(l) != n {
					continue
				}
				P := &Poly{name: name, p: p, q: q, n: n}
				id := map[Perm]int16{}
				for i, g := range l {
					id[g] = int16(i)
				}
				P.mul = make([][]int16, n)
				P.inv = make([]int16, n)
				P.sgn = make([]int8, n)
				P.ord = make([]int, n)
				for i, g := range l {
					P.mul[i] = make([]int16, n)
					for j, h := range l {
						k := id[pmul(g, h)]
						P.mul[i][j] = k
						if k == 0 {
							P.inv[i] = int16(j)
						}
					}
					P.ord[i] = pord(g)
				}
				for k := 0; k < 3; k++ {
					P.rs[k] = make([]int16, n)
					for i := range l {
						P.rs[k][i] = P.mul[i][id[s[k]]]
					}
				}
				P.sgn[0] = 1
				ok := true
				for i := 0; i < n; i++ { // BFS order of closure guarantees sgn[i] known
					for k := 0; k < 3; k++ {
						j := P.rs[k][i]
						if P.sgn[j] == 0 {
							P.sgn[j] = -P.sgn[i]
						} else if P.sgn[j] != -P.sgn[i] {
							ok = false
						}
					}
				}
				if !ok {
					continue
				}
				return P
			}
		}
	}
	panic("no Coxeter generators")
}

// all subgroups up to conjugacy with element orders in {1,2,3,4,6}, sorted by decreasing order
func (P *Poly) subgroups() [][]int16 {
	type key [2]uint64
	mk := func(l []int16) (k key) {
		for _, x := range l {
			k[x>>6] |= 1 << uint(x&63)
		}
		return
	}
	clos := func(gens []int16) []int16 {
		seen := make([]bool, P.n)
		seen[0] = true
		l := []int16{0}
		for i := 0; i < len(l); i++ {
			for _, g := range gens {
				h := P.mul[l[i]][g]
				if !seen[h] {
					seen[h] = true
					l = append(l, h)
				}
			}
		}
		sort.Slice(l, func(a, b int) bool { return l[a] < l[b] })
		return l
	}
	seen := map[key]bool{}
	var reps [][]int16
	all := [][]int16{{0}}
	seen[mk([]int16{0})] = true
	for i := 0; i < len(all); i++ {
		H := all[i]
		for g := int16(0); int(g) < P.n; g++ {
			G := clos(append(append([]int16{}, H...), g))
			k := mk(G)
			if !seen[k] {
				seen[k] = true
				all = append(all, G)
			}
		}
	}
	done := map[key]bool{}
	for _, H := range all {
		if done[mk(H)] {
			continue
		}
		for g := 0; g < P.n; g++ {
			var c []int16
			for _, h := range H {
				c = append(c, P.mul[P.mul[g][h]][P.inv[g]])
			}
			done[mk(c)] = true
		}
		ok := true
		for _, h := range H {
			o := P.ord[h]
			if o == 5 || o > 6 {
				ok = false
			}
		}
		if ok {
			reps = append(reps, H)
		}
	}
	sort.SliceStable(reps, func(a, b int) bool { return len(reps[a]) > len(reps[b]) })
	return reps
}

// chamber system X = S\W with labels sig[i][x] in S: t_x s_i = sig * t_{x s_i}
type Sys struct {
	P    *Poly
	S    []int16
	sidx []int // position of a group element in S, -1 otherwise
	n    int
	t    []int16
	s    [3][]int16
	sig  [3][]int16 // group element
	sgn  []int8
	aut  [][]int16
	face []int16   // face orbit of a chamber
	fch  [][]int16 // chambers of a face orbit
	nf   int
	refl bool // S contains a reflection
	opts [][]Opt
}

// a way to glue face orbit f: images of its chambers
type Opt struct {
	f, g   int16
	x      []int16 // chambers of f
	y      []int16 // partners
	ex, ey []int16 // one entry per edge of f
	px, py []int16 // one entry per pair of edges (used by quickOK)
}

func newSys(P *Poly, S []int16) *Sys {
	X := &Sys{P: P, S: S}
	X.sidx = make([]int, P.n)
	for i := range X.sidx {
		X.sidx[i] = -1
	}
	for i, s := range S {
		X.sidx[s] = i
	}
	co := make([]int16, P.n)
	for i := range co {
		co[i] = -1
	}
	for w := 0; w < P.n; w++ {
		if co[w] >= 0 {
			continue
		}
		for _, s := range S {
			co[P.mul[s][w]] = int16(X.n)
		}
		X.t = append(X.t, int16(w))
		X.n++
	}
	X.sgn = make([]int8, X.n)
	for x := 0; x < X.n; x++ {
		X.sgn[x] = P.sgn[X.t[x]]
	}
	for i := 0; i < 3; i++ {
		X.s[i] = make([]int16, X.n)
		X.sig[i] = make([]int16, X.n)
		for x := 0; x < X.n; x++ {
			w := P.rs[i][X.t[x]]
			X.s[i][x] = co[w]
			X.sig[i][x] = P.mul[w][P.inv[X.t[co[w]]]]
			if X.sidx[X.sig[i][x]] < 0 {
				panic("sig")
			}
			if X.s[i][x] == int16(x) {
				X.refl = true
			}
		}
	}
	seen := map[string]bool{}
	for g := 0; g < P.n; g++ {
		ok := true
		for _, s := range S {
			if X.sidx[P.mul[P.mul[g][s]][P.inv[g]]] < 0 {
				ok = false
			}
		}
		if !ok {
			continue
		}
		a := make([]int16, X.n)
		for x := range a {
			a[x] = co[P.mul[g][X.t[x]]]
		}
		k := fmt.Sprint(a)
		if !seen[k] {
			seen[k] = true
			X.aut = append(X.aut, a)
		}
	}
	X.face = make([]int16, X.n)
	for i := range X.face {
		X.face[i] = -1
	}
	for x := 0; x < X.n; x++ {
		if X.face[x] >= 0 {
			continue
		}
		l := []int16{int16(x)}
		X.face[x] = int16(X.nf)
		for i := 0; i < len(l); i++ {
			for k := 0; k < 2; k++ {
				y := X.s[k][l[i]]
				if X.face[y] < 0 {
					X.face[y] = int16(X.nf)
					l = append(l, y)
				}
			}
		}
		X.fch = append(X.fch, l)
		X.nf++
	}
	X.opts = make([][]Opt, X.nf)
	for f := 0; f < X.nf; f++ {
		for y := 0; y < X.n; y++ {
			if o, ok := X.mkopt(f, int16(y)); ok {
				X.opts[f] = append(X.opts[f], o)
			}
		}
	}
	return X
}

func (X *Sys) mkopt(f int, y0 int16) (o Opt, ok bool) {
	img := make([]int16, X.n)
	for i := range img {
		img[i] = -1
	}
	l := X.fch[f]
	if len(X.fch[X.face[y0]]) != len(l) {
		return
	}
	img[l[0]] = y0
	for i := 0; i < len(l); i++ {
		for k := 0; k < 2; k++ {
			a, b := X.s[k][l[i]], X.s[k][img[l[i]]]
			if img[a] < 0 {
				img[a] = b
			} else if img[a] != b {
				return
			}
		}
	}
	o = Opt{f: int16(f), g: X.face[y0]}
	used := map[int16]bool{}
	for _, x := range l {
		if used[img[x]] {
			return
		}
		used[img[x]] = true
		if o.g == o.f && img[img[x]] != x {
			return
		}
		o.x = append(o.x, x)
		o.y = append(o.y, img[x])
	}
	return o, true
}
