package main

// Boundary count, Lemma 8.6 in a weaker form (trivial stabilizer, strict dodecahedral tilings, k > 0 mirror faces): D = F x R^j with j >= 1, so the
// orbifold Euler characteristic of (boundary of D)/H is 0. With k faces of weight 1 and 5k/2 edges this gives
// sum over the vertex orbits on mirrors of 1/a = 3k/2, a = order of the cone point of the link orbifold (1 if none).

type bnd struct {
	k    int
	need int // 3k
	vs   []bvert
}

type bvert struct {
	fix int   // order of a cone point from a 2-fold axis in a face (1 if none), 0 = more than one: impossible
	cyc []int // interior edge orbits (cycles), one entry per <s2,s3>-orbit in the link
}

func (q *Q) boundary(L *Leaf) *bnd {
	k := 0
	for x := 0; x < q.n; x++ {
		if q.s[3][x] == x {
			k++
		}
	}
	if k == 0 || !bctl && (q.n != 120 || !strict) {
		return nil
	}
	B := &bnd{k: k / (2 * q.p.q), need: 3 * k / 10}
	seen := make([]bool, q.n)
	for w := 0; w < L.nv; w++ {
		mir := false
		V := bvert{fix: 1}
		for x := 0; x < q.n; x++ {
			if L.vo[x] != w {
				continue
			}
			if q.s[3][x] == x {
				mir = true
			}
			if q.s[3][x] == q.s[1][x] && x < q.s[1][x] {
				if V.fix == 1 {
					V.fix = 2
				} else {
					V.fix = 0
				}
			}
			if seen[x] {
				continue
			}
			// <s2,s3>-orbit
			st := []int{x}
			seen[x] = true
			path := false
			for i := 0; i < len(st); i++ {
				for _, y := range []int{q.s[2][st[i]], q.s[3][st[i]]} {
					if y == st[i] {
						path = true
					}
					if !seen[y] {
						seen[y] = true
						st = append(st, y)
					}
				}
			}
			if !path {
				V.cyc = append(V.cyc, L.eo[x])
			}
		}
		if mir {
			B.vs = append(B.vs, V)
		}
	}
	return B
}

// Is there a choice of the orders of the interior edges at the mirror vertices with sum 1/a = 3k/2 (and v*r >= 3)?
func (B *bnd) possible(L *Leaf) bool {
	if 2*len(B.vs) < B.need {
		return false
	}
	var es []int
	v := make([]int, len(L.rs))
	for _, V := range B.vs {
		for _, e := range V.cyc {
			if v[e] == 0 {
				v[e] = 1
				es = append(es, e)
			}
		}
	}
	var rec func(i int) bool
	rec = func(i int) bool {
		if i == len(es) {
			return B.ok(v)
		}
		for _, w := range []int{1, 2, 3, 4, 6} {
			if w*L.rs[es[i]] >= 3 {
				v[es[i]] = w
				if rec(i + 1) {
					return true
				}
			}
		}
		return false
	}
	return rec(0)
}

func (B *bnd) ok(v []int) bool {
	s := 0 // in units of 1/12
	for _, V := range B.vs {
		a := V.fix
		if a == 0 {
			return false
		}
		for _, e := range V.cyc {
			if v[e] > 1 {
				if a > 1 {
					return false // two cone points: not the quotient of a disc by a cyclic group
				}
				a = v[e]
			}
		}
		s += 12 / a
	}
	return s == 6*B.need
}

// keep the branchings that satisfy the boundary count
func (B *bnd) filter(L *Leaf) {
	out := L.branches[:0]
	for _, br := range L.branches {
		if B.ok(br) {
			out = append(out, br)
		}
	}
	L.branches = out
}

// control: the excess 12*(sum 1/a - k(p/2-1)) for accepted symbols with trivial stabilizer; must be 0 or 24/|H|
func (B *bnd) excess(p int, v []int) int {
	s := 0
	for _, V := range B.vs {
		a := V.fix
		for _, e := range V.cyc {
			if v[e] > 1 {
				a *= v[e]
			}
		}
		s += 12 / a
	}
	return s - 12*B.k*(p-2)/2
}

var bctl = opt("boundary") != ""
