package main

import (
	"math"
)

// Explicit development of the link sphere of a vertex orbit from the symbol (simple tiles: every link cell is a triangle).
// It is the universal cover of the link orbifold, built as a chamber system by coset enumeration: triangles are added at
// open edges, a fan with the full number of triangles is closed, a fan that is too long makes two chambers coincide.
type dev struct {
	ch   []int
	n    [4][]int // neighbours for s1, s2, s3 (index 1..3), -1 = unknown
	par  []int    // union-find
	live int
	mrg  bool // some chambers were identified
	todo [][2]int
}

func (d *dev) find(a int) int {
	if !d.mrg {
		return a
	}
	for d.par[a] != a {
		d.par[a] = d.par[d.par[a]]
		a = d.par[a]
	}
	return a
}

func (d *dev) nb(k, a int) int {
	z := d.n[k][a]
	if !d.mrg || z < 0 {
		return z
	}
	return d.find(z)
}

func (d *dev) tri(q *Q, x int) int {
	b := len(d.ch)
	c := x
	for i := 0; i < 6; i++ {
		d.ch = append(d.ch, c)
		d.par = append(d.par, b+i)
		d.n[3] = append(d.n[3], -1)
		if i%2 == 0 {
			c = q.s[1][c]
			d.n[1] = append(d.n[1], b+i+1)
			d.n[2] = append(d.n[2], b+(i+5)%6)
		} else {
			c = q.s[2][c]
			d.n[1] = append(d.n[1], b+i-1)
			d.n[2] = append(d.n[2], b+(i+1)%6)
		}
	}
	d.live += 6
	return b
}

// set the s3-neighbour, with the consequence for the s1-neighbours; merges what must coincide
func (d *dev) glue(u, w int) {
	a, b := d.nb(1, u), d.nb(1, w)
	d.set3(u, w)
	d.set3(d.find(a), d.find(b))
	d.run()
}

func (d *dev) set3(u, w int) {
	u, w = d.find(u), d.find(w)
	if z := d.nb(3, u); z >= 0 {
		d.todo = append(d.todo, [2]int{z, w})
	} else {
		d.n[3][u] = w
	}
	if z := d.nb(3, w); z >= 0 {
		d.todo = append(d.todo, [2]int{z, u})
	} else {
		d.n[3][w] = u
	}
}

func (d *dev) run() {
	for len(d.todo) > 0 {
		t := d.todo[len(d.todo)-1]
		d.todo = d.todo[:len(d.todo)-1]
		a, b := d.find(t[0]), d.find(t[1])
		if a == b {
			continue
		}
		if a > b {
			a, b = b, a
		}
		d.par[b] = a
		d.mrg = true
		d.live--
		for k := 1; k < 4; k++ {
			x, y := d.n[k][a], d.n[k][b]
			if x < 0 {
				d.n[k][a] = y
			} else if y >= 0 {
				d.todo = append(d.todo, [2]int{x, y})
			}
		}
	}
}

// 1: the link sphere with edge numbers m is a simplicial complex; 0: it has a loop or a double edge; -1: the development
// does not close up within the size cap (number of triangles)
func (q *Q) linkOK(x0 int, m []int, cap int) int {
	if q.corner33(m, x0) {
		return 0
	}
	d := &q.dv
	d.mrg = false
	d.ch, d.par, d.live, d.todo = d.ch[:0], d.par[:0], 0, d.todo[:0]
	for k := 1; k < 4; k++ {
		d.n[k] = d.n[k][:0]
	}
	d.tri(q, x0)
	// fan at the link vertex of i, walked from i away from its s3 side; true if something was closed or merged
	fan := func(i int) bool {
		z := i
		for t := 1; ; t++ {
			z = d.nb(2, z)
			y := d.nb(3, z)
			if t == m[d.ch[i]] {
				if y == i {
					return false // complete
				}
				if y >= 0 {
					d.todo = append(d.todo, [2]int{y, i})
					d.run()
				} else {
					d.glue(i, z)
				}
				return true
			}
			if y < 0 {
				return false
			}
			if y == i { // closed too early: the fan length must divide m, impossible for a sphere of the right size
				return false
			}
			z = y
		}
	}
	for i := 0; i < len(d.ch); i++ {
		if len(d.ch) > 60*cap+600 {
			return -1
		}
		for d.par[i] == i && d.nb(3, i) < 0 {
			if fan(i) {
				continue
			}
			if d.par[i] != i {
				break
			}
			if a := d.nb(1, i); fan(a) {
				continue
			}
			if d.par[i] != i || d.nb(3, i) >= 0 {
				break
			}
			d.glue(i, d.tri(q, q.s[3][d.ch[i]]))
		}
	}
	// the fans must have exactly the right length; otherwise repeat the relators until nothing changes
	exact := !d.mrg
	if exact {
		if len(q.lv) < len(d.ch) {
			q.lv = make([]int, 2*len(d.ch))
		}
		for i := range d.ch {
			q.lv[i] = 0
		}
		for i := range d.ch {
			if q.lv[i] != 0 {
				continue
			}
			t, z := 0, i
			for q.lv[z] == 0 {
				q.lv[z] = 1
				z = d.n[2][z]
				q.lv[z] = 1
				z = d.n[3][z]
				t++
			}
			if z != i || t != m[d.ch[i]] {
				exact = false
				break
			}
		}
	}
	for ch := !exact; ch; {
		ch = false
		for i := range d.ch {
			for d.par[i] == i && fan(i) {
				ch = true
			}
		}
	}
	N := d.live
	if N > 6*cap {
		return -1
	}
	if len(q.lv) < len(d.ch) {
		q.lv = make([]int, 2*len(d.ch))
	}
	V := q.lv[:len(d.ch)]
	for i := range V {
		V[i] = -1
	}
	nv := 0
	for i := range V {
		if d.par[i] != i || V[i] >= 0 {
			continue
		}
		z := i
		for V[z] < 0 {
			V[z] = nv
			z = d.nb(2, z)
			V[z] = nv
			z = d.nb(3, z)
			if z < 0 {
				return -1
			}
		}
		nv++
	}
	if 12*(nv-2) != N {
		return -1 // not a sphere: V = F/2 + 2, F = N/6
	}
	if len(q.lm) < nv*nv {
		q.lm = make([]int, 2*nv*nv)
	}
	q.lms++
	for i := range V {
		if d.par[i] != i {
			continue
		}
		j, k := d.nb(1, i), d.nb(3, i)
		l := d.nb(3, j)
		if j < i || k < i || l < i {
			continue // each edge has four chambers; take the least one
		}
		a, b := V[i], V[j]
		if a == b {
			return 0
		}
		if a > b {
			a, b = b, a
		}
		if q.lm[a*nv+b] == q.lms {
			return 0
		}
		q.lm[a*nv+b] = q.lms
	}
	return 1
}

// is there a choice of the edge orders at the closed vertex orbit B (list of chambers) with a spherical simplicial link?
func (q *Q) vertexFeasible(B []int) bool {
	q.st2++
	st := q.st2
	if len(q.mk) < q.n {
		q.mk = make([]int, q.n)
		q.ec = make([]int, q.n)
		q.mv = make([]int, q.n)
	}
	var rs, cnt []int
	in := map[int]bool{}
	for _, x := range B {
		in[x] = true
	}
	for _, x := range B {
		if q.mk[x] == st {
			continue
		}
		r, z := 0, x
		for {
			z = q.s[3][q.s[2][z]]
			r++
			if z == x {
				break
			}
		}
		k := len(rs)
		rs = append(rs, r)
		cnt = append(cnt, 0)
		T := []int{x}
		q.mk[x] = st
		q.ec[x] = k
		for i := 0; i < len(T); i++ {
			if in[T[i]] {
				cnt[k]++
			}
			for _, y := range []int{q.s[0][T[i]], q.s[2][T[i]], q.s[3][T[i]]} {
				if y >= 0 && q.mk[y] != st {
					q.mk[y] = st
					q.ec[y] = k
					T = append(T, y)
				}
			}
		}
	}
	k := 0.0
	for e := range rs {
		k += float64(cnt[e]) * (1/float64(least(rs[e])) - q.off)
	}
	v := make([]int, len(rs))
	var rec func(i int, k float64) bool
	rec = func(i int, k float64) bool {
		if k < kmin {
			return false
		}
		if i == len(rs) {
			n := 4 / k
			if math.Abs(n-math.Round(n)) > 1e-6 || !ords[int(math.Round(n))] {
				return false
			}
			for _, x := range B {
				q.mv[x] = v[q.ec[x]] * rs[q.ec[x]]
			}
			r := q.linkOK(B[0], q.mv, len(B)*int(math.Round(n))/6)
			if r < 0 {
				stat2[4]++
			}
			return r != 0
		}
		for _, w := range []int{1, 2, 3, 4, 6} {
			if w*rs[i] < 3 {
				continue
			}
			v[i] = w
			if rec(i+1, k+float64(cnt[i])*(1/float64(w*rs[i])-1/float64(least(rs[i])))) {
				return true
			}
		}
		return false
	}
	return rec(0, k)
}

// keep only the branchings whose vertex links are all simplicial
func (q *Q) filterLinks(L *Leaf) {
	type key [2]string
	memo := map[string]bool{}
	first := make([]int, L.nv)
	for x := q.n - 1; x >= 0; x-- {
		first[L.vo[x]] = x
	}
	var K [][]int
	for w := 0; w < L.nv; w++ {
		var es []int
		for e, c := range L.cnt[w] {
			if c > 0 {
				es = append(es, e)
			}
		}
		K = append(K, es)
	}
	m := make([]int, q.n)
	out := L.branches[:0]
	for _, br := range L.branches {
		ok := true
		for w := 0; w < L.nv && ok; w++ {
			b := make([]byte, 0, len(K[w])+1)
			b = append(b, byte(w))
			for _, e := range K[w] {
				b = append(b, byte(br[e]))
			}
			r, h := memo[string(b)]
			if !h {
				for x := range m {
					m[x] = br[L.eo[x]] * L.rs[L.eo[x]]
				}
				z := q.linkOK(first[w], m, 48*q.n/6)
				if z < 0 {
					stat2[7]++ // the development did not close: undecided here, left to the test with the homomorphism
				}
				r = z != 0
				memo[string(b)] = r
			}
			ok = r
		}
		if ok {
			out = append(out, br)
		}
	}
	L.branches = out
}

// quick rejection: a corner of the vertex orbit of x0 with exactly two edges of degree 3 (Lemma 7.1 of the paper)
func (q *Q) corner33(m []int, x0 int) bool {
	p := &q.pr
	k0 := q.corn[x0]
	q.cst++
	if len(q.cs) < len(p.ce) {
		q.cs = make([]int, len(p.ce))
	}
	st := append(q.cq[:0], k0)
	q.cs[k0] = q.cst
	for i := 0; i < len(st); i++ {
		k := st[i]
		n := 0
		for _, x := range p.ce[k] {
			if m[x] == 3 {
				n++
			}
		}
		if n == 2 {
			return true
		}
		for _, x := range q.ch.cf[k] {
			if j := q.corn[q.s[3][x]]; q.cs[j] != q.cst {
				q.cs[j] = q.cst
				st = append(st, j)
			}
		}
	}
	q.cq = st
	return false
}
