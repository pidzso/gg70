// pentagonal_maps lists the maps on the sphere with F pentagons and all degrees at least 3.
//
// The command "pentagonal_maps F" lists all of them in which two pentagons share at most one edge. Each is tested for being a pentagonal
// map in the sense of the paper and for condition (C). The command "pentagonal_maps control F" makes the same search with a branch left
// out at every 50th node; the count of the hits must detect this.
//
// Method: rooted maps. The root is a corner at a vertex of largest degree D; the D pentagons round it are laid first. Then an unglued
// side at an open corner with most pentagons is glued to a new pentagon or to a side of its boundary cycle. Every pair (map, root) comes
// exactly once, so a class of maps must be hit (roots of the class)/(orientation preserving automorphisms) times. This is tested for
// every class ("hit errors").
//
// Pentagon f has the darts 5f, ..., 5f+4 (sides with a direction, counterclockwise).
package main

import (
	"fmt"
	"os"
	"sort"
	"strconv"
)

const MX = 140

var (
	F, S, D int
	glue    [MX]int8 // dart -> dart, -1 when unglued
	nf, nd  int
	nx, pv  [MX]int // boundary cycle through the unglued darts
	tc      [MX]int // tc[d]: number of pentagons at the corner between d and nx[d]
	adj     [40][40]bool
	excess  int // sum over closed vertices and open corners of max(0, pentagons-3)
	left    int // unglued darts
	hits    = map[string]int{}
	reps    = map[string][]int{}
	nodes   int64
	control bool
)

func low(t int) int {
	if t > 3 {
		return t - 3
	}
	return 0
}

func next(d int) int { return d/5*5 + (d%5+1)%5 }
func prev(d int) int { return d/5*5 + (d%5+4)%5 }

func newFace() int {
	for i := 0; i < 5; i++ {
		glue[nd+i] = -1
	}
	nd += 5
	nf++
	return nf - 1
}

func link(a, b int) { nx[a] = b; pv[b] = a }

// glue dart d to dart 0 of a new pentagon
func addFace(d int) (undo func()) {
	f := newFace()
	a := 5 * f
	p, n := pv[d], nx[d]
	tp, tn := tc[p], tc[d]
	g := d / 5
	ex := excess
	glue[d] = int8(a)
	glue[a] = int8(d)
	adj[f][g], adj[g][f] = true, true
	excess -= low(tp) + low(tn)
	link(p, a+1)
	tc[p] = tp + 1
	for i := 1; i < 4; i++ {
		link(a+i, a+i+1)
		tc[a+i] = 1
	}
	link(a+4, n)
	tc[a+4] = tn + 1
	excess += low(tp+1) + low(tn+1)
	left += 3
	return func() {
		left -= 3
		excess = ex
		link(p, d)
		link(d, n)
		tc[p] = tp
		tc[d] = tn
		adj[f][g], adj[g][f] = false, false
		glue[d] = -1
		nf--
		nd -= 5
	}
}

// glue two darts of one boundary cycle; ok=false when a condition is broken (undo must be called all the same)
func join(d, e int) (ok bool, undo func()) {
	f, g := d/5, e/5
	pd, nd1, pe, ne := pv[d], nx[d], pv[e], nx[e]
	tpd, td, tpe, te := tc[pd], tc[d], tc[pe], tc[e]
	ex := excess
	undo = func() {
		glue[d], glue[e] = -1, -1
		adj[f][g], adj[g][f] = false, false
		excess = ex
		left += 2
		link(pd, d)
		link(d, nd1)
		link(pe, e)
		link(e, ne)
		tc[pd], tc[d], tc[pe], tc[e] = tpd, td, tpe, te
	}
	glue[d], glue[e] = int8(e), int8(d)
	adj[f][g], adj[g][f] = true, true
	left -= 2
	ok = true
	closeV := func(t int) {
		if t < 3 || t > D {
			ok = false
		}
	}
	if nd1 == e {
		closeV(td)
	} else {
		excess -= low(td) + low(tpe)
		link(pe, nd1)
		tc[pe] = tpe + td
		excess += low(tc[pe])
		if nx[pe] == pe {
			ok = false
		}
	}
	if ne == d {
		closeV(te)
	} else {
		excess -= low(te) + low(tpd)
		link(pd, ne)
		tc[pd] = tpd + te
		excess += low(tc[pd])
		if nx[pd] == pd {
			ok = false
		}
	}
	return ok, undo
}

func rec() {
	nodes++
	if left == 0 {
		if nf == F {
			record()
		}
		return
	}
	d, bt := -1, -1 // the open corner with most pentagons
	for x := 0; x < nd; x++ {
		if glue[x] < 0 && tc[x] > bt {
			bt = tc[x]
			d = x
		}
	}
	skip := control && nodes%50 == 0
	if nf < F && !skip && tc[d]+1 <= D && tc[pv[d]]+1 <= D {
		u := addFace(d)
		if excess <= S {
			rec()
		}
		u()
	}
	for e := nx[d]; e != d; {
		ne := nx[e]
		if e/5 != d/5 && !adj[e/5][d/5] {
			ok, u := join(d, e)
			if ok && excess <= S {
				rec()
			}
			u()
		}
		e = ne
	}
}

// canonical labelling of the darts by breadth first search from r, mirrored if mir
func codeFrom(r int, mir bool) string {
	lab := make([]int, nd)
	for i := range lab {
		lab[i] = -1
	}
	ord := make([]int, 0, nd)
	put := func(d int) {
		if lab[d] < 0 {
			for x := d; lab[x] < 0; {
				lab[x] = len(ord)
				ord = append(ord, x)
				if mir {
					x = prev(x)
				} else {
					x = next(x)
				}
			}
		}
	}
	put(r)
	code := make([]byte, 0, nd)
	for i := 0; i < len(ord); i++ {
		g := int(glue[ord[i]])
		put(g)
		code = append(code, byte(lab[g]))
	}
	return string(code)
}

func record() {
	best := ""
	for r := 0; r < nd; r++ {
		for _, m := range []bool{false, true} {
			c := codeFrom(r, m)
			if best == "" || c < best {
				best = c
			}
		}
	}
	hits[best]++
	if hits[best] == 1 {
		g := make([]int, nd)
		for i := range g {
			g[i] = int(glue[i])
		}
		reps[best] = g
	}
}

// analysis of one finished map given only by the gluing of its darts
func analyse(g []int) (deg []int, simple, poly bool, short, nonfacial [7]int, bad6 int, roots, aut int) {
	n := len(g)
	vt := make([]int, n) // tail vertex of a dart: orbit of d -> next(g[d])
	for i := range vt {
		vt[i] = -1
	}
	nv := 0
	for d := 0; d < n; d++ {
		if vt[d] < 0 {
			c := 0
			for x := d; vt[x] < 0; x = next(g[x]) {
				vt[x] = nv
				c++
			}
			deg = append(deg, c)
			nv++
		}
	}
	if nv-n/2+F != 2 {
		panic("not a sphere")
	}
	A := make([]map[int]int, nv) // neighbour -> dart
	for i := range A {
		A[i] = map[int]int{}
	}
	simple = true
	for d := 0; d < n; d++ {
		a, b := vt[d], vt[next(d)]
		if _, x := A[a][b]; a == b || x {
			simple = false
		}
		A[a][b] = d
	}
	// polyhedral: the pentagons are circuits, and two of them share nothing, one vertex, or one edge
	poly = simple
	fv := make([]map[int]bool, F)
	for f := range fv {
		fv[f] = map[int]bool{}
		for i := 0; i < 5; i++ {
			fv[f][vt[5*f+i]] = true
		}
		if len(fv[f]) != 5 {
			poly = false
		}
	}
	for f := 0; f < F; f++ {
		for h := 0; h < f; h++ {
			c, e := 0, 0
			for v := range fv[f] {
				if fv[h][v] {
					c++
				}
			}
			for i := 0; i < 5; i++ {
				if g[5*f+i]/5 == h {
					e++
				}
			}
			if !(c == 0 && e == 0 || c == 1 && e == 0 || c == 2 && e == 1) {
				poly = false
			}
		}
	}
	if !simple {
		return
	}
	common := func(a, b, c int) bool { // edges ab, bc in one pentagon
		for _, d := range []int{A[a][b], A[b][a]} {
			for _, e := range []int{A[b][c], A[c][b]} {
				if d/5 == e/5 {
					return true
				}
			}
		}
		return false
	}
	// all circuits up to length 6, each once: smallest vertex first, second < last
	var path [8]int
	var walk func(l int)
	walk = func(l int) {
		for y := range A[path[l-1]] {
			if y == path[0] && l >= 3 && path[1] < path[l-1] {
				short[l]++
				facial := false
				if l == 5 {
					for f := range fv {
						all := true
						for i := 0; i < 5; i++ {
							all = all && fv[f][path[i]]
						}
						facial = facial || all
					}
				}
				if !facial {
					nonfacial[l]++
				}
				if l == 6 {
					for i := 0; i < 6; i++ {
						if common(path[i], path[(i+1)%6], path[(i+2)%6]) {
							bad6++
							break
						}
					}
				}
			}
			if y <= path[0] || l == 6 {
				continue
			}
			ok := true
			for i := 1; i < l; i++ {
				if path[i] == y {
					ok = false
				}
			}
			if ok {
				path[l] = y
				walk(l + 1)
			}
		}
	}
	for v := 0; v < nv; v++ {
		path[0] = v
		walk(1)
	}
	// roots, orientation preserving automorphisms, chirality
	mxd := 0
	for _, x := range deg {
		if x > mxd {
			mxd = x
		}
	}
	nd, nf = n, F
	for i := range g {
		glue[i] = int8(g[i])
	}
	ref := codeFrom(0, false)
	chiral := true
	for d := 0; d < n; d++ {
		if codeFrom(d, false) == ref {
			aut++
		}
		if codeFrom(d, true) == ref {
			chiral = false
		}
		if deg[vt[d]] == mxd {
			roots++
		}
	}
	if chiral {
		roots *= 2
	}
	return
}

func main() {
	F, _ = strconv.Atoi(os.Args[len(os.Args)-1])
	control = os.Args[1] == "control"
	if 5*F > 127 { // a dart is held in an int8 (glue); with F >= 26 the search would run on wrong data
		fmt.Println("F", F, "is too large: at most 25 pentagons")
		return
	}
	S = F/2 - 6 // sum of (degree - 3) over all vertices
	for D = 3; D <= 3+S && D <= F; D++ {
		// D pentagons round a vertex: dart 5i+4 enters the centre, dart 5i leaves it
		nf, nd = 0, 0
		for i := 0; i < D; i++ {
			newFace()
			for j := 0; j < D; j++ {
				adj[i][j] = false
			}
		}
		for i := 0; i < D; i++ {
			j := (i + 1) % D
			glue[5*i+4] = int8(5 * j)
			glue[5*j] = int8(5*i + 4)
			adj[i][j], adj[j][i] = true, true
			link(5*i+1, 5*i+2)
			tc[5*i+1] = 1
			link(5*i+2, 5*i+3)
			tc[5*i+2] = 1
			link(5*i+3, 5*j+1)
			tc[5*i+3] = 2
		}
		excess = D - 3
		left = 3 * D
		rec()
	}
	keys := []string{}
	for k := range reps {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	pol, viol, badhits := 0, 0, 0
	for _, k := range keys {
		deg, s, p, sh, nonf, b6, roots, aut := analyse(reps[k])
		if p {
			pol++
		}
		if s && hits[k]*aut != roots {
			badhits++
		}
		v := nonf[3]+nonf[4]+nonf[5]+b6 > 0
		if v && p {
			viol++
		}
		hist := map[int]int{}
		for _, x := range deg {
			hist[x]++
		}
		if !control {
			fmt.Printf("map: vertices by degree %v, 5-circuits %d, non-facial circuits of length 3, 4, 5: %v, 6-circuits not taut %d, automorphisms %d, violates (C) %v\n",
				hist, sh[5], nonf[3:6], b6, aut, v)
		}
	}
	fmt.Println("F", F, "classes", len(keys), "pentagonal maps", pol, "violating", viol, "hit errors", badhits, "nodes", nodes)
}
